import MUSes.Dpll

/-! # The verified SAT solver as a constraint solver: constraint `i` is the clause `F i` -/

namespace MUSes

variable {n v : ℕ}

def tagged (F : Fin n → Clause v) (S : Finset (Fin n)) : List (Fin n × Clause v) :=
  ((List.finRange n).filter (· ∈ S)).map fun i => (i, F i)

theorem mem_tagged {F : Fin n → Clause v} {S : Finset (Fin n)} {p : Fin n × Clause v} :
    p ∈ tagged F S ↔ p.1 ∈ S ∧ p.2 = F p.1 := by
  rcases p with ⟨i, c⟩
  simp only [tagged, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
    decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨j, hj, rfl, rfl⟩; exact ⟨hj, rfl⟩
  · rintro ⟨hi, rfl⟩; exact ⟨i, hi, rfl, rfl⟩

def cnfCheck (F : Fin n → Clause v) (S : Finset (Fin n)) : Answer n :=
  match search (tagged F S) with
  | .sat f => .sat (Finset.univ.filter fun i => SatC f (F i))
  | .unsat C => .unsat (C ∩ S)

/-- No assumption is left here: the solver's correctness is proved. -/
def cnfSolver (F : Fin n → Clause v) : Solver n where
  Sat S := ∃ f : Fin v → Bool, ∀ i ∈ S, SatC f (F i)
  mono := fun hST ⟨f, hf⟩ => ⟨f, fun i hi => hf i (hST hi)⟩
  check := cnfCheck F
  check_sat := by
    intro S T h
    unfold cnfCheck at h
    split at h
    · next f hf =>
      cases h
      refine ⟨fun i hi => ?_, f, fun i hi => (Finset.mem_filter.1 hi).2⟩
      exact Finset.mem_filter.2 ⟨Finset.mem_univ i,
        (search_spec _).1 f hf (i, F i) (mem_tagged.2 ⟨hi, rfl⟩)⟩
    · cases h
  check_unsat := by
    intro S C h
    unfold cnfCheck at h
    split at h
    · cases h
    · next C' hC =>
      cases h
      refine ⟨Finset.inter_subset_right, ?_⟩
      rintro ⟨f, hf⟩
      refine (search_spec _).2 C' hC f fun p hp hpC => ?_
      obtain ⟨hpS, hpF⟩ := mem_tagged.1 hp
      rw [hpF]
      exact hf p.1 (Finset.mem_inter.2 ⟨hpC, hpS⟩)

end MUSes
