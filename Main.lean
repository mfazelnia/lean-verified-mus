import MUSes

/-! Command line: `marco [--low] file.cnf` or `marco --z3 [--low] file.smt2`.
The file parsing and printing here are not verified; the enumeration is. -/

open MUSes

def parseLit (v : ℕ) (x : ℤ) : Except String (Lit v) :=
  if h : x.natAbs - 1 < v then .ok (⟨x.natAbs - 1, h⟩, decide (0 < x))
  else .error s!"literal {x} is out of range (the header declares {v} variables)"

def parseDimacs (text : String) : Except String ((v : ℕ) × Array (Clause v)) := do
  let lines := (text.splitOn "\n").map fun l =>
    (l.split Char.isWhitespace).toList.map (·.toString) |>.filter (· ≠ "")
  let lines := lines.filter fun l => l ≠ [] ∧ l.head? ≠ some "c"
  match lines with
  | ["p", "cnf", v, n] :: rest =>
    let some v := v.toNat? | throw "bad header"
    let some n := n.toNat? | throw "bad header"
    let mut out : Array (Clause v) := #[]
    let mut cur : Clause v := []
    for tok in rest.flatten do
      let some x := tok.toInt? | throw s!"unexpected token '{tok}'"
      if x = 0 then
        out := out.push cur.reverse
        cur := []
      else
        cur := (← parseLit v x) :: cur
    unless cur.isEmpty do throw "last clause is not terminated by 0"
    unless out.size = n do throw s!"header declares {n} clauses, found {out.size}"
    return ⟨v, out⟩
  | _ => throw "expected a 'p cnf <variables> <clauses>' header"

def printMap {n : ℕ} (label : Fin n → String) (r : Map n) : IO Unit := do
  let line (S : Finset (Fin n)) :=
    String.join (((List.finRange n).filter (· ∈ S)).map fun i => " " ++ label i)
  for U in r.mus.reverse do IO.println s!"MUS{line U}"
  for M in r.mss.reverse do IO.println s!"MSS{line M}"

/-- The built-in, verified solver. -/
def runCnf (b : Bias) (text : String) : IO Unit := do
  let ⟨_, cs⟩ ← IO.ofExcept (parseDimacs text)
  printMap (fun i => toString (i.val + 1)) (marco (cnfSolver fun i : Fin cs.size => cs[i]) b)

/-- A CNF as a Z3 script. -/
def cnfScript (text : String) : Except String Z3.Script := do
  let ⟨v, cs⟩ ← parseDimacs text
  let decls := (List.range v).toArray.map fun i => s!"(declare-const x{i + 1} Bool)"
  let lit (l : Lit v) := if l.2 then s!"x{l.1.val + 1}" else s!"(not x{l.1.val + 1})"
  return cs.foldl (init := { setup := decls }) fun s c =>
    s.addConstraint (.atom s!"(or false {" ".intercalate (c.map lit)})")

/-- The same enumeration, trusting Z3 for the answers. -/
def runZ3 (b : Bias) (s : Z3.Script) : IO Unit := do
  let r ← Z3.withZ3 s fun z => (marcoProg s.labels.size b).runM (Z3.check z s)
  printMap (fun i => s.labels[i]) r

def usage : String := "usage: marco [--z3] [--low] <file>\n\
  \n  <file>  DIMACS CNF, or SMT-LIB (.smt2) with --z3\
  \n  --z3    use Z3 (trusted) instead of the built-in verified solver\
  \n  --low   find MSSes early instead of MUSes"

def main (args : List String) : IO UInt32 := do
  let (flags, files) := args.partition (·.startsWith "--")
  let [file] := files | IO.eprintln usage; return 2
  unless flags.all (· ∈ ["--z3", "--low"]) do IO.eprintln usage; return 2
  let b := if "--low" ∈ flags then Bias.low else .high
  try
    let text ← IO.FS.readFile file
    if "--z3" ∈ flags then
      runZ3 b (← IO.ofExcept (if file.endsWith ".cnf" then cnfScript text else Z3.readScript text))
    else if file.endsWith ".smt2" then throw (.userError "SMT-LIB files need --z3")
    else runCnf b text
    return 0
  catch e => IO.eprintln s!"error: {e}"; return 1
