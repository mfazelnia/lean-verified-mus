import Mathlib.Data.Fintype.Powerset
import Mathlib.Order.Minimal

/-! # Constraint solvers, MUSes and MSSes

Constraints are numbered `0, …, n-1`; a subset of them is a `Finset (Fin n)`. -/

namespace MUSes

variable {n : ℕ}

/-- A solver's answer about a set `S`: a satisfiable superset of `S`, or an unsatisfiable core. -/
inductive Answer (n : ℕ) where
  | sat (T : Finset (Fin n))
  | unsat (C : Finset (Fin n))

/-- What satisfiability means for the constraints, in any logic: the only requirement is that
removing constraints keeps a set satisfiable. -/
structure Constraints (n : ℕ) where
  Sat : Finset (Fin n) → Prop
  mono : ∀ {S T}, S ⊆ T → Sat T → Sat S

/-- The answer `a` to "is `S` satisfiable?" is correct. -/
def Constraints.Correct (P : Constraints n) (S : Finset (Fin n)) : Answer n → Prop
  | .sat T => S ⊆ T ∧ P.Sat T
  | .unsat C => C ⊆ S ∧ ¬ P.Sat C

/-- A solver written in Lean, with a proof that it is correct. -/
structure Solver (n : ℕ) extends Constraints n where
  check : Finset (Fin n) → Answer n
  correct : ∀ S, toConstraints.Correct S (check S)

/-- Minimal unsatisfiable subset. -/
def IsMUS (s : Constraints n) (S : Finset (Fin n)) : Prop := Minimal (fun T => ¬ s.Sat T) S

/-- Maximal satisfiable subset. -/
def IsMSS (s : Constraints n) (S : Finset (Fin n)) : Prop := Maximal s.Sat S

theorem isMUS_of_erase {s : Constraints n} {S : Finset (Fin n)} (h : ¬ s.Sat S)
    (h' : ∀ i ∈ S, s.Sat (S.erase i)) : IsMUS s S := by
  refine ⟨h, fun T hT hTS i hi => ?_⟩
  by_contra hiT
  exact hT (s.mono (Finset.subset_erase.2 ⟨hTS, hiT⟩) (h' i hi))

theorem isMSS_of_insert {s : Constraints n} {S : Finset (Fin n)} (h : s.Sat S)
    (h' : ∀ i, i ∉ S → ¬ s.Sat (insert i S)) : IsMSS s S := by
  refine ⟨h, fun T hT hST i hi => ?_⟩
  by_contra hiS
  exact h' i hiS (s.mono (Finset.insert_subset hi hST) hT)

end MUSes
