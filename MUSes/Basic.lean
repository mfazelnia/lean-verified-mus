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

/-- A correct solver. The `check_*` fields are the "solver is correct" assumption. -/
structure Solver (n : ℕ) where
  Sat : Finset (Fin n) → Prop
  mono : ∀ {S T}, S ⊆ T → Sat T → Sat S
  check : Finset (Fin n) → Answer n
  check_sat : ∀ {S T}, check S = .sat T → S ⊆ T ∧ Sat T
  check_unsat : ∀ {S C}, check S = .unsat C → C ⊆ S ∧ ¬ Sat C

/-- Minimal unsatisfiable subset. -/
def IsMUS (s : Solver n) (S : Finset (Fin n)) : Prop := Minimal (fun T => ¬ s.Sat T) S

/-- Maximal satisfiable subset. -/
def IsMSS (s : Solver n) (S : Finset (Fin n)) : Prop := Maximal s.Sat S

theorem isMUS_of_erase {s : Solver n} {S : Finset (Fin n)} (h : ¬ s.Sat S)
    (h' : ∀ i ∈ S, s.Sat (S.erase i)) : IsMUS s S := by
  refine ⟨h, fun T hT hTS i hi => ?_⟩
  by_contra hiT
  exact hT (s.mono (Finset.subset_erase.2 ⟨hTS, hiT⟩) (h' i hi))

theorem isMSS_of_insert {s : Solver n} {S : Finset (Fin n)} (h : s.Sat S)
    (h' : ∀ i, i ∉ S → ¬ s.Sat (insert i S)) : IsMSS s S := by
  refine ⟨h, fun T hT hST i hi => ?_⟩
  by_contra hiS
  exact h' i hiS (s.mono (Finset.insert_subset hi hST) hT)

end MUSes
