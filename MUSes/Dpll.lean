import MUSes.Basic
import Mathlib.Data.List.MinMax

/-! # A small verified SAT solver that returns models and unsatisfiable cores

DPLL with unit propagation (it branches on a shortest clause) and backjumping (it skips the
second branch when the first branch's core does not depend on the decision).
Clauses carry tags; a core is a set of tags. -/

namespace MUSes

variable {v : ℕ} {ι : Type} [DecidableEq ι]

/-- `(x, true)` is `x`, `(x, false)` is `¬x`. -/
abbrev Lit (v : ℕ) := Fin v × Bool
abbrev Clause (v : ℕ) := List (Lit v)

def neg (l : Lit v) : Lit v := (l.1, !l.2)

def SatC (f : Fin v → Bool) (c : Clause v) : Prop := ∃ l ∈ c, f l.1 = l.2

instance (f : Fin v → Bool) (c : Clause v) : Decidable (SatC f c) := by
  unfold SatC; infer_instance

/-- Simplify the clauses under the assumption that `l` is true. -/
def assign (l : Lit v) : List (ι × Clause v) → List (ι × Clause v)
  | [] => []
  | p :: ps =>
    if l ∈ p.2 then assign l ps else (p.1, p.2.filter (· ≠ neg l)) :: assign l ps

def size : List (ι × Clause v) → ℕ
  | [] => 0
  | p :: ps => p.2.length + size ps

omit [DecidableEq ι] in
theorem size_assign_le (l : Lit v) (cls : List (ι × Clause v)) :
    size (assign l cls) ≤ size cls := by
  induction cls with
  | nil => simp [assign]
  | cons p ps ih =>
    have := List.length_filter_le (fun x => decide (x ≠ neg l)) p.2
    unfold assign
    split <;> simp only [size] <;> omega

omit [DecidableEq ι] in
theorem size_assign_lt {l : Lit v} {cls : List (ι × Clause v)} {p : ι × Clause v}
    (hp : p ∈ cls) (h : l ∈ p.2 ∨ neg l ∈ p.2) : size (assign l cls) < size cls := by
  induction cls with
  | nil => simp at hp
  | cons q qs ih =>
    have hle := size_assign_le l qs
    have hf := List.length_filter_le (fun x => decide (x ≠ neg l)) q.2
    rcases List.mem_cons.1 hp with rfl | hp
    · unfold assign
      split
      · next hl =>
        have := List.length_pos_of_mem hl
        simp only [size]; omega
      · next hl =>
        have hn := h.resolve_left hl
        have : (p.2.filter (fun x => decide (x ≠ neg l))).length < p.2.length :=
          List.length_filter_lt_length_iff_exists.2 ⟨neg l, hn, by simp⟩
        simp only [size]; omega
    · have := ih hp
      unfold assign
      split <;> simp only [size] <;> omega

omit [DecidableEq ι] in
theorem mem_assign {l : Lit v} {cls : List (ι × Clause v)} {q : ι × Clause v} :
    q ∈ assign l cls ↔ ∃ p ∈ cls, l ∉ p.2 ∧ q = (p.1, p.2.filter (· ≠ neg l)) := by
  induction cls with
  | nil => simp [assign]
  | cons p ps ih =>
    unfold assign
    split <;> simp_all

inductive Result (ι : Type) (v : ℕ) where
  | sat (f : Fin v → Bool)
  | unsat (C : Finset ι)

theorem neg_neg' (l : Lit v) : neg (neg l) = l := by simp [neg]

def search (cls : List (ι × Clause v)) : Result ι v :=
  match _h : cls.argmin (fun p => p.2.length) with
  | none => .sat fun _ => true
  | some (i, []) => .unsat {i}
  | some (_, l :: _) =>
    match search (assign l cls) with
    | .sat f => .sat (Function.update f l.1 l.2)
    | .unsat C₁ =>
      if ∀ p ∈ cls, p.1 ∈ C₁ → neg l ∉ p.2 then .unsat C₁
      else
        match search (assign (neg l) cls) with
        | .sat f => .sat (Function.update f l.1 (!l.2))
        | .unsat C₂ => .unsat (C₁ ∪ C₂)
termination_by size cls
decreasing_by
  · exact size_assign_lt (List.argmin_mem _h) (by simp)
  · exact size_assign_lt (List.argmin_mem _h) (by simp [neg_neg'])

omit [DecidableEq ι] in
/-- A model of the simplified clauses extends to a model of the original ones. -/
theorem model_update {l : Lit v} {cls : List (ι × Clause v)} {f : Fin v → Bool}
    (h : ∀ q ∈ assign l cls, SatC f q.2) :
    ∀ p ∈ cls, SatC (Function.update f l.1 l.2) p.2 := by
  intro p hp
  by_cases hl : l ∈ p.2
  · exact ⟨l, hl, by simp⟩
  · obtain ⟨k, hk, hfk⟩ := h _ (mem_assign.2 ⟨p, hp, hl, rfl⟩)
    simp only [ne_eq, decide_not, List.mem_filter, Bool.not_eq_eq_eq_not, Bool.not_true,
      decide_eq_false_iff_not] at hk
    refine ⟨k, hk.1, ?_⟩
    have hne : k.1 ≠ l.1 := by
      intro he
      rcases k with ⟨x, a⟩
      rcases l with ⟨y, b⟩
      simp only at he
      subst he
      cases a <;> cases b <;> simp_all [neg]
    rw [Function.update_of_ne hne]
    exact hfk

omit [DecidableEq ι] in
/-- A model in which `l` is true also satisfies the simplified clauses. -/
theorem model_assign {l : Lit v} {f : Fin v → Bool} (hl : f l.1 = l.2) {p : ι × Clause v}
    (h : SatC f p.2) : SatC f (p.2.filter (· ≠ neg l)) := by
  obtain ⟨k, hk, hfk⟩ := h
  refine ⟨k, ?_, hfk⟩
  simp only [ne_eq, decide_not, List.mem_filter, Bool.not_eq_eq_eq_not, Bool.not_true,
    decide_eq_false_iff_not]
  refine ⟨hk, ?_⟩
  rintro rfl
  simp [neg, hl] at hfk

def Result.Correct (cls : List (ι × Clause v)) : Result ι v → Prop
  | .sat f => ∀ p ∈ cls, SatC f p.2
  | .unsat C => ∀ f, ¬ ∀ p ∈ cls, p.1 ∈ C → SatC f p.2

theorem search_correct (cls : List (ι × Clause v)) : (search cls).Correct cls := by
  rw [search]
  split
  · next h =>
    rw [List.argmin_eq_none] at h
    subst h
    intro p hp
    simp at hp
  · next i h =>
    intro f hf
    have := hf _ (List.argmin_mem h) (Finset.mem_singleton_self i)
    simp [SatC] at this
  · next i l c h =>
    have lt₁ : size (assign l cls) < size cls :=
      size_assign_lt (List.argmin_mem h) (by simp)
    have lt₂ : size (assign (neg l) cls) < size cls :=
      size_assign_lt (List.argmin_mem h) (by simp [neg_neg'])
    have ih₁ := search_correct (assign l cls)
    split
    · next f hf =>
      rw [hf] at ih₁
      exact model_update ih₁
    · next C₁ hC₁ =>
      rw [hC₁] at ih₁
      split
      · next hind =>
        intro f hf
        refine ih₁ f fun q hq hqC => ?_
        obtain ⟨p, hp, -, rfl⟩ := mem_assign.1 hq
        have he : p.2.filter (· ≠ neg l) = p.2 := by
          refine List.filter_eq_self.2 fun k hk => ?_
          simp only [ne_eq, decide_not, Bool.not_eq_eq_eq_not, Bool.not_true,
            decide_eq_false_iff_not]
          rintro rfl
          exact hind p hp hqC hk
        simp only [he]
        exact hf p hp hqC
      · have ih₂ := search_correct (assign (neg l) cls)
        split
        · next f hf =>
          rw [hf] at ih₂
          exact model_update (l := neg l) ih₂
        · next C₂ hC₂ =>
          rw [hC₂] at ih₂
          intro f hf
          by_cases hl : f l.1 = l.2
          · refine ih₁ f fun q hq hqC => ?_
            obtain ⟨p, hp, -, rfl⟩ := mem_assign.1 hq
            exact model_assign hl (hf p hp (Finset.mem_union_left _ hqC))
          · refine ih₂ f fun q hq hqC => ?_
            obtain ⟨p, hp, -, rfl⟩ := mem_assign.1 hq
            refine model_assign (l := neg l) ?_ (hf p hp (Finset.mem_union_right _ hqC))
            exact Bool.eq_not.2 hl
termination_by size cls

theorem search_spec (cls : List (ι × Clause v)) :
    (∀ f, search cls = .sat f → ∀ p ∈ cls, SatC f p.2) ∧
    (∀ C, search cls = .unsat C → ∀ f, ¬ ∀ p ∈ cls, p.1 ∈ C → SatC f p.2) := by
  have h := search_correct cls
  constructor
  · intro f hf; rwa [hf] at h
  · intro C hC; rwa [hC] at h

end MUSes
