import MUSes

/-! Command line: `lake exe marco [--low] file.cnf` (DIMACS CNF).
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

def showSet {n : ℕ} (S : Finset (Fin n)) : String :=
  " ".intercalate (((List.finRange n).filter (· ∈ S)).map fun i => toString (i.val + 1))

def run (b : Bias) (file : String) : IO UInt32 := do
  match parseDimacs (← IO.FS.readFile file) with
  | .error e => IO.eprintln s!"error: {e}"; return 1
  | .ok ⟨_, cs⟩ =>
    let r := marco (cnfSolver fun i : Fin cs.size => cs[i]) b
    for U in r.mus.reverse do IO.println s!"MUS {showSet U}"
    for M in r.mss.reverse do IO.println s!"MSS {showSet M}"
    return 0

def main : List String → IO UInt32
  | ["--low", file] => run .low file
  | [file] => run .high file
  | _ => do IO.eprintln "usage: marco [--low] file.cnf"; return 2
