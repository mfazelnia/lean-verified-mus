import MUSes.Prog

/-! # Z3 as the solver

Nothing in this file is verified: Z3's answers, and the text exchanged with it, are trusted.
Each `(assert …)` of an SMT-LIB file is one constraint. -/

namespace MUSes.Z3

inductive Sexp where
  | atom (s : String)
  | list (xs : List Sexp)
deriving Inhabited

partial def Sexp.toString : Sexp → String
  | .atom s => s
  | .list xs => "(" ++ " ".intercalate (xs.map Sexp.toString) ++ ")"

/-- Split into parentheses and atoms, dropping comments. Strings and `|symbols|` are kept whole. -/
partial def tokenize (cs : List Char) (out : Array String := #[]) : Except String (Array String) :=
  match cs with
  | [] => .ok out
  | '(' :: cs => tokenize cs (out.push "(")
  | ')' :: cs => tokenize cs (out.push ")")
  | ';' :: cs => tokenize (cs.dropWhile (· ≠ '\n')) out
  | '"' :: cs => quoted '"' cs ['"']
  | '|' :: cs => quoted '|' cs ['|']
  | c :: cs =>
    if c.isWhitespace then tokenize cs out
    else
      let stop := fun d : Char => d.isWhitespace || "();\"|".contains d
      tokenize (cs.dropWhile (!stop ·)) (out.push (String.ofList (c :: cs.takeWhile (!stop ·))))
where
  quoted (q : Char) (cs acc : List Char) : Except String (Array String) :=
    match cs with
    | [] => .error s!"missing closing {q}"
    | c :: cs =>
      if c ≠ q then quoted q cs (c :: acc)
      else if q = '"' ∧ cs.head? = some '"' then quoted q cs.tail ('"' :: '"' :: acc)
      else tokenize cs (out.push (String.ofList (c :: acc).reverse))

def parse (text : String) : Except String (List Sexp) := do
  let mut stack : List (List Sexp) := []
  let mut cur : List Sexp := []
  for t in ← tokenize text.toList do
    if t = "(" then
      stack := cur :: stack
      cur := []
    else if t = ")" then
      match stack with
      | [] => throw "unexpected ')'"
      | up :: rest =>
        cur := .list cur.reverse :: up
        stack := rest
    else cur := .atom t :: cur
  unless stack.isEmpty do throw "missing ')'"
  return cur.reverse

/-- The commands to send to Z3 once, and a label for each constraint. -/
structure Script where
  setup : Array String := #[]
  labels : Array String := #[]

def sel (i : ℕ) : String := s!"marco!sel!{i}"
def body (i : ℕ) : String := s!"marco!body!{i}"

/-- Constraint `i` becomes `sel i → body i`, so assuming `sel i` switches it on. -/
def Script.addConstraint (s : Script) (e : Sexp) : Script :=
  let i := s.labels.size
  let (e, name) := match e with
    | .list [.atom "!", e, .atom ":named", .atom x] => (e, x)
    | _ => (e, toString (i + 1))
  { setup := s.setup ++ #[s!"(define-fun {body i} () Bool {e.toString})",
      s!"(declare-const {sel i} Bool)", s!"(assert (=> {sel i} {body i}))"]
    labels := s.labels.push name }

def readScript (text : String) : Except String Script := do
  let mut s : Script := {}
  for cmd in ← parse text do
    match cmd with
    | .list [.atom "assert", e] => s := s.addConstraint e
    | .list (.atom c :: args) =>
      if c ∈ ["set-logic", "declare-const", "declare-fun", "declare-sort", "declare-datatype",
          "declare-datatypes", "define-const", "define-fun", "define-fun-rec", "define-funs-rec",
          "define-sort"] then
        s := { s with setup := s.setup.push cmd.toString }
      else if c = "set-option" then
        let some (.atom o) := args.head? | throw "bad set-option"
        if o = ":timeout" ∨ o = ":rlimit" ∨ o.startsWith ":smt." then
          s := { s with setup := s.setup.push cmd.toString }
        else unless o.startsWith ":produce-" ∨ o = ":print-success" do
          throw s!"unsupported option '{o}'"
      else unless c ∈ ["check-sat", "get-model", "get-unsat-core", "get-value", "get-info",
          "set-info", "echo", "exit"] do
        throw s!"unsupported command '{c}'"
    | _ => throw s!"unexpected '{cmd.toString}'"
  return s

abbrev Proc := IO.Process.Child { stdin := .piped, stdout := .piped, stderr := .inherit }

/-- Send commands and return everything Z3 prints in reply. -/
partial def send (z : Proc) (cmds : String) : IO String := do
  z.stdin.putStr (cmds ++ "\n(echo \"marco!end\")\n")
  z.stdin.flush
  let rec go (acc : String) : IO String := do
    let line ← z.stdout.getLine
    if line.isEmpty then throw (.userError s!"Z3 stopped unexpectedly {acc}")
    if line.trimAscii.toString = "marco!end" then return acc
    go (acc ++ line)
  let out ← go ""
  if (out.splitOn "(error").length > 1 then
    throw (.userError s!"Z3 reported: {out.trimAscii}")
  return out

def reply (z : Proc) (cmds : String) : IO (List Sexp) := do
  match parse (← send z cmds) with
  | .ok r => return r
  | .error e => throw (.userError s!"cannot read Z3's reply: {e}")

/-- Ask Z3 about `S`. Anything other than a clear answer is an error, never a guess. -/
def check (z : Proc) (s : Script) {n : ℕ} (S : Finset (Fin n)) : IO (Answer n) := do
  let all := List.finRange n
  let inS := all.filter (· ∈ S)
  let names (f : ℕ → String) (is : List (Fin n)) := " ".intercalate (is.map fun i => f i)
  match ← reply z s!"(check-sat-assuming ({names sel inS}))" with
  | [.atom "sat"] =>
    -- constraints outside `S` that the model happens to satisfy
    let rest := all.filter (· ∉ S)
    if rest.isEmpty then return .sat S
    let [.list vals] ← reply z s!"(get-value ({names body rest}))"
      | throw (.userError "unexpected reply to get-value")
    unless vals.length = rest.length do throw (.userError "unexpected reply to get-value")
    let extra := (rest.zip vals).filterMap fun
      | (i, .list [_, .atom "true"]) => some i
      | _ => none
    return .sat (S ∪ extra.toFinset)
  | [.atom "unsat"] =>
    let [.list core] ← reply z "(get-unsat-assumptions)"
      | throw (.userError "unexpected reply to get-unsat-assumptions")
    let mut C : Finset (Fin n) := ∅
    for x in core do
      let some i := inS.find? fun (i : Fin n) => sel i.val = x.toString
        | throw (.userError s!"unexpected constraint {x.toString} in Z3's core")
      C := insert i C
    return .unsat C
  | [.atom "unknown"] =>
    let shown := " ".intercalate (inS.map fun i => s.labels.getD i "?")
    throw (.userError s!"Z3 answered 'unknown' for constraints: {shown}\n\
      Stopping, because the results could be wrong or incomplete.")
  | r => throw (.userError s!"unexpected reply from Z3: {" ".intercalate (r.map (·.toString))}")

/-- Start Z3, load the script, run `f`, and shut Z3 down again. -/
def withZ3 {α : Type} (s : Script) (f : Proc → IO α) : IO α := do
  let z ← (IO.Process.spawn
      { cmd := "z3", args := #["-in", "-smt2"], stdin := .piped, stdout := .piped,
        stderr := .inherit }).tryCatch
    fun e => throw (.userError s!"cannot start z3, is it installed? ({e})")
  try
    let out ← send z ("(set-option :produce-unsat-assumptions true)\n" ++
      "\n".intercalate s.setup.toList)
    unless out.trimAscii.isEmpty do throw (.userError s!"unexpected output from Z3: {out}")
    f z
  finally
    try z.kill catch _ => pure ()
    discard z.wait

end MUSes.Z3
