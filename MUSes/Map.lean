import MUSes.Dpll

/-! # The map: which subsets are already explored, and how to pick the next seed -/

namespace MUSes

variable {n : ℕ}

/-- The MSSes and MUSes found so far. -/
structure Map (n : ℕ) where
  mss : List (Finset (Fin n))
  mus : List (Finset (Fin n))

/-- Everything below a known MSS and above a known MUS is explored. -/
def Map.Explored (m : Map n) (S : Finset (Fin n)) : Prop :=
  (∃ M ∈ m.mss, S ⊆ M) ∨ ∃ U ∈ m.mus, U ⊆ S

instance (m : Map n) : DecidablePred m.Explored := fun S => by
  unfold Map.Explored; infer_instance

/-- `high`: maximal seeds, finds MUSes early. `low`: minimal seeds, finds MSSes early. -/
inductive Bias where
  | high
  | low

/-- The map formula: leave out something from each MUS, include something outside each MSS. -/
def Map.clauses (m : Map n) : List (Unit × Clause n) :=
  m.mss.map (fun M => ((), ((List.finRange n).filter (· ∉ M)).map (·, true))) ++
  m.mus.map (fun U => ((), ((List.finRange n).filter (· ∈ U)).map (·, false)))

def trues (f : Fin n → Bool) : Finset (Fin n) := Finset.univ.filter fun i => f i = true

theorem Map.clauses_iff (m : Map n) (f : Fin n → Bool) :
    (∀ p ∈ m.clauses, SatC f p.2) ↔ ¬ m.Explored (trues f) := by
  have h1 : ∀ M : Finset (Fin n),
      SatC f (((List.finRange n).filter (· ∉ M)).map (·, true)) ↔ ¬ trues f ⊆ M := by
    intro M
    simp only [SatC, trues, Finset.subset_iff]
    simp
    grind
  have h2 : ∀ U : Finset (Fin n),
      SatC f (((List.finRange n).filter (· ∈ U)).map (·, false)) ↔ ¬ U ⊆ trues f := by
    intro U
    simp only [SatC, trues, Finset.subset_iff]
    simp
  simp only [Map.clauses, List.mem_append, List.mem_map, Map.Explored]
  constructor
  · rintro h (⟨M, hM, hs⟩ | ⟨U, hU, hs⟩)
    · exact (h1 M).1 (h _ (.inl ⟨M, hM, rfl⟩)) hs
    · exact (h2 U).1 (h _ (.inr ⟨U, hU, rfl⟩)) hs
  · rintro h p (⟨M, hM, rfl⟩ | ⟨U, hU, rfl⟩)
    · exact (h1 M).2 fun hs => h (.inl ⟨M, hM, hs⟩)
    · exact (h2 U).2 fun hs => h (.inr ⟨U, hU, hs⟩)

/-- Add constraints while no known MUS gets included. -/
def maximize (mus : List (Finset (Fin n))) : List (Fin n) → Finset (Fin n) → Finset (Fin n)
  | [], S => S
  | i :: is, S => maximize mus is (if ∃ U ∈ mus, U ⊆ insert i S then S else insert i S)

/-- Drop constraints while the set stays outside every known MSS. -/
def minimize (mss : List (Finset (Fin n))) : List (Fin n) → Finset (Fin n) → Finset (Fin n)
  | [], S => S
  | i :: is, S => minimize mss is (if ∃ M ∈ mss, S.erase i ⊆ M then S else S.erase i)

theorem maximize_spec (mus : List (Finset (Fin n))) (is : List (Fin n)) (S : Finset (Fin n))
    (h : ¬ ∃ U ∈ mus, U ⊆ S) :
    S ⊆ maximize mus is S ∧ (¬ ∃ U ∈ mus, U ⊆ maximize mus is S) ∧
    ∀ i ∈ is, i ∉ maximize mus is S → ∃ U ∈ mus, U ⊆ insert i (maximize mus is S) := by
  induction is generalizing S with
  | nil => simpa [maximize] using h
  | cons i is ih =>
    unfold maximize
    split
    · next hc =>
      obtain ⟨a, b, c⟩ := ih S h
      refine ⟨a, b, fun j hj hjn => ?_⟩
      rcases List.mem_cons.1 hj with rfl | hj
      · obtain ⟨U, hU, hs⟩ := hc
        exact ⟨U, hU, hs.trans (Finset.insert_subset_insert _ a)⟩
      · exact c j hj hjn
    · next hc =>
      obtain ⟨a, b, c⟩ := ih _ hc
      refine ⟨(Finset.subset_insert _ _).trans a, b, fun j hj hjn => ?_⟩
      rcases List.mem_cons.1 hj with rfl | hj
      · exact absurd (a (Finset.mem_insert_self _ _)) hjn
      · exact c j hj hjn

theorem minimize_spec (mss : List (Finset (Fin n))) (is : List (Fin n)) (S : Finset (Fin n))
    (h : ¬ ∃ M ∈ mss, S ⊆ M) :
    minimize mss is S ⊆ S ∧ (¬ ∃ M ∈ mss, minimize mss is S ⊆ M) ∧
    ∀ i ∈ is, i ∈ minimize mss is S → ∃ M ∈ mss, (minimize mss is S).erase i ⊆ M := by
  induction is generalizing S with
  | nil => simpa [minimize] using h
  | cons i is ih =>
    unfold minimize
    split
    · next hc =>
      obtain ⟨a, b, c⟩ := ih S h
      refine ⟨a, b, fun j hj hjn => ?_⟩
      rcases List.mem_cons.1 hj with rfl | hj
      · obtain ⟨M, hM, hs⟩ := hc
        exact ⟨M, hM, (Finset.erase_subset_erase _ a).trans hs⟩
      · exact c j hj hjn
    · next hc =>
      obtain ⟨a, b, c⟩ := ih _ hc
      refine ⟨a.trans (Finset.erase_subset _ _), b, fun j hj hjn => ?_⟩
      rcases List.mem_cons.1 hj with rfl | hj
      · exact absurd (a hjn) (Finset.notMem_erase _ _)
      · exact c j hj hjn

/-- What a seed guarantees: unexplored, and extremal among unexplored sets. -/
def Map.IsSeed (m : Map n) (b : Bias) (S : Finset (Fin n)) : Prop :=
  ¬ m.Explored S ∧
  match b with
  | .high => ∀ T, S ⊂ T → m.Explored T
  | .low => ∀ T, T ⊂ S → m.Explored T

def Map.nextSeed (m : Map n) (b : Bias) : Option (Finset (Fin n)) :=
  match search m.clauses with
  | .unsat _ => none
  | .sat f =>
    match b with
    | .high => some (maximize m.mus (List.finRange n) (trues f))
    | .low => some (minimize m.mss (List.finRange n) (trues f))

theorem Map.nextSeed_none {m : Map n} {b : Bias} (h : m.nextSeed b = none)
    (S : Finset (Fin n)) : m.Explored S := by
  unfold Map.nextSeed at h
  split at h
  · next C hC =>
    by_contra hS
    have ht : trues (fun i => decide (i ∈ S)) = S := by ext; simp [trues]
    rw [← ht] at hS
    exact (search_spec _).2 C hC _ fun p hp _ => (m.clauses_iff _).2 hS p hp
  · cases b <;> simp at h

theorem Map.nextSeed_some {m : Map n} {b : Bias} {S : Finset (Fin n)}
    (h : m.nextSeed b = some S) : m.IsSeed b S := by
  unfold Map.nextSeed at h
  split at h
  · simp at h
  · next f hf =>
    have hne := (m.clauses_iff f).1 ((search_spec _).1 f hf)
    have hM : ¬ ∃ M ∈ m.mss, trues f ⊆ M := fun h => hne (.inl h)
    have hU : ¬ ∃ U ∈ m.mus, U ⊆ trues f := fun h => hne (.inr h)
    cases b
    · obtain ⟨a, b, c⟩ := maximize_spec m.mus (List.finRange n) _ hU
      simp only [Option.some.injEq] at h
      rw [h] at a b c
      refine ⟨?_, fun T hT => ?_⟩
      · rintro (⟨M, hm, hs⟩ | hs)
        · exact hM ⟨M, hm, a.trans hs⟩
        · exact b hs
      · have hs := hT.1
        obtain ⟨i, hi, hiS⟩ := Finset.exists_of_ssubset hT
        obtain ⟨U, hu, hUs⟩ := c i (List.mem_finRange i) hiS
        exact .inr ⟨U, hu, hUs.trans (Finset.insert_subset hi hs)⟩
    · obtain ⟨a, b, c⟩ := minimize_spec m.mss (List.finRange n) _ hM
      simp only [Option.some.injEq] at h
      rw [h] at a b c
      refine ⟨?_, fun T hT => ?_⟩
      · rintro (hs | ⟨U, hu, hs⟩)
        · exact b hs
        · exact hU ⟨U, hu, hs.trans a⟩
      · have hs := hT.1
        obtain ⟨i, hi, hiT⟩ := Finset.exists_of_ssubset hT
        obtain ⟨M, hm, hMs⟩ := c i (List.mem_finRange i) hi
        exact .inl ⟨M, hm, (Finset.subset_erase.2 ⟨hs, hiT⟩).trans hMs⟩

end MUSes
