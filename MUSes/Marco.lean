import MUSes.Map

/-! # MARCO: enumerate all MUSes and MSSes -/

namespace MUSes

variable {n : ℕ}

/-- Shrink an unsatisfiable set to an MUS. Skips the solver call when a known MSS already shows
that `i` is needed, and jumps to the core after a successful removal. -/
def shrink (s : Solver n) (mss : List (Finset (Fin n))) :
    List (Fin n) → Finset (Fin n) → Finset (Fin n)
  | [], S => S
  | i :: is, S =>
    if i ∉ S ∨ ∃ M ∈ mss, S.erase i ⊆ M then shrink s mss is S
    else
      match s.check (S.erase i) with
      | .sat _ => shrink s mss is S
      | .unsat C => shrink s mss is C

/-- Grow a satisfiable set to an MSS. Skips the solver call when a known MUS already shows that
`i` cannot be added, and jumps to the satisfied set after a successful addition. -/
def grow (s : Solver n) (mus : List (Finset (Fin n))) :
    List (Fin n) → Finset (Fin n) → Finset (Fin n)
  | [], S => S
  | i :: is, S =>
    if i ∈ S ∨ ∃ U ∈ mus, U ⊆ insert i S then grow s mus is S
    else
      match s.check (insert i S) with
      | .sat T => grow s mus is T
      | .unsat _ => grow s mus is S

theorem shrink_subset (s : Solver n) (mss : List (Finset (Fin n))) (is : List (Fin n))
    (S : Finset (Fin n)) : shrink s mss is S ⊆ S := by
  induction is generalizing S with
  | nil => simp [shrink]
  | cons i is ih =>
    unfold shrink
    split
    · exact ih S
    · split
      · exact ih S
      · next C hC =>
        exact (ih C).trans ((s.check_unsat hC).1.trans (Finset.erase_subset _ _))

theorem subset_grow (s : Solver n) (mus : List (Finset (Fin n))) (is : List (Fin n))
    (S : Finset (Fin n)) : S ⊆ grow s mus is S := by
  induction is generalizing S with
  | nil => simp [grow]
  | cons i is ih =>
    unfold grow
    split
    · exact ih S
    · split
      · next T hT =>
        exact ((Finset.subset_insert _ _).trans (s.check_sat hT).1).trans (ih T)
      · exact ih S

theorem shrink_spec {s : Solver n} {mss : List (Finset (Fin n))} (hmss : ∀ M ∈ mss, IsMSS s M)
    (is : List (Fin n)) (S : Finset (Fin n)) (h : ¬ s.Sat S) :
    ¬ s.Sat (shrink s mss is S) ∧
    ∀ i ∈ is, i ∈ shrink s mss is S → s.Sat ((shrink s mss is S).erase i) := by
  induction is generalizing S with
  | nil => simpa [shrink] using h
  | cons i is ih =>
    -- if `i` is needed in `S`, it is needed in whatever `S` shrinks to
    have keep : (i ∈ S → s.Sat (S.erase i)) → ¬ s.Sat (shrink s mss is S) ∧
        ∀ j ∈ i :: is, j ∈ shrink s mss is S → s.Sat ((shrink s mss is S).erase j) := by
      intro hi
      refine ⟨(ih S h).1, fun j hj hjs => ?_⟩
      have hsub := shrink_subset s mss is S
      rcases List.mem_cons.1 hj with rfl | hj
      · exact s.mono (Finset.erase_subset_erase _ hsub) (hi (hsub hjs))
      · exact (ih S h).2 j hj hjs
    unfold shrink
    split
    · next hc =>
      refine keep fun hi => ?_
      obtain ⟨M, hM, hs⟩ := hc.resolve_left (not_not.2 hi)
      exact s.mono hs (hmss M hM).1
    · split
      · next T hT => exact keep fun _ => s.mono (s.check_sat hT).1 (s.check_sat hT).2
      · next C hC =>
        obtain ⟨hCs, hCu⟩ := s.check_unsat hC
        refine ⟨(ih C hCu).1, fun j hj hjs => ?_⟩
        rcases List.mem_cons.1 hj with rfl | hj
        · exact absurd (hCs (shrink_subset s mss is C hjs)) (Finset.notMem_erase _ _)
        · exact (ih C hCu).2 j hj hjs

theorem grow_spec {s : Solver n} {mus : List (Finset (Fin n))} (hmus : ∀ U ∈ mus, IsMUS s U)
    (is : List (Fin n)) (S : Finset (Fin n)) (h : s.Sat S) :
    s.Sat (grow s mus is S) ∧
    ∀ i ∈ is, i ∉ grow s mus is S → ¬ s.Sat (insert i (grow s mus is S)) := by
  induction is generalizing S with
  | nil => simpa [grow] using h
  | cons i is ih =>
    have keep : (i ∉ S → ¬ s.Sat (insert i S)) → s.Sat (grow s mus is S) ∧
        ∀ j ∈ i :: is, j ∉ grow s mus is S → ¬ s.Sat (insert j (grow s mus is S)) := by
      intro hi
      refine ⟨(ih S h).1, fun j hj hjs => ?_⟩
      have hsub := subset_grow s mus is S
      rcases List.mem_cons.1 hj with rfl | hj
      · exact fun hsat => hi (fun hjS => hjs (hsub hjS))
          (s.mono (Finset.insert_subset_insert _ hsub) hsat)
      · exact (ih S h).2 j hj hjs
    unfold grow
    split
    · next hc =>
      refine keep fun hi hsat => ?_
      obtain ⟨U, hU, hs⟩ := hc.resolve_left hi
      exact (hmus U hU).1 (s.mono hs hsat)
    · split
      · next T hT =>
        obtain ⟨hTs, hTsat⟩ := s.check_sat hT
        refine ⟨(ih T hTsat).1, fun j hj hjs => ?_⟩
        rcases List.mem_cons.1 hj with rfl | hj
        · exact absurd (subset_grow s mus is T (hTs (Finset.mem_insert_self _ _))) hjs
        · exact (ih T hTsat).2 j hj hjs
      · next C hC =>
        exact keep fun _ hsat => (s.check_unsat hC).2 (s.mono (s.check_unsat hC).1 hsat)

/-- One iteration: turn the seed into a new MSS or MUS and block it.
With maximal seeds a satisfiable seed is already an MSS; with minimal seeds an unsatisfiable
seed is already an MUS. -/
def explore (s : Solver n) (b : Bias) (m : Map n) (S : Finset (Fin n)) : Map n :=
  match b, s.check S with
  | .high, .sat _ => ⟨S :: m.mss, m.mus⟩
  | .high, .unsat C => ⟨m.mss, shrink s m.mss (List.finRange n) C :: m.mus⟩
  | .low, .sat T => ⟨grow s m.mus (List.finRange n) T :: m.mss, m.mus⟩
  | .low, .unsat _ => ⟨m.mss, S :: m.mus⟩

theorem explored_explore (s : Solver n) (b : Bias) (m : Map n) (S : Finset (Fin n)) :
    (explore s b m S).Explored S ∧ ∀ T, m.Explored T → (explore s b m S).Explored T := by
  have hM : ∀ M, S ⊆ M → (⟨M :: m.mss, m.mus⟩ : Map n).Explored S ∧
      ∀ T, m.Explored T → (⟨M :: m.mss, m.mus⟩ : Map n).Explored T := by
    intro M h
    refine ⟨.inl ⟨M, by simp, h⟩, ?_⟩
    rintro T (⟨N, hN, hs⟩ | hs)
    · exact .inl ⟨N, by simp [hN], hs⟩
    · exact .inr hs
  have hU : ∀ U, U ⊆ S → (⟨m.mss, U :: m.mus⟩ : Map n).Explored S ∧
      ∀ T, m.Explored T → (⟨m.mss, U :: m.mus⟩ : Map n).Explored T := by
    intro U h
    refine ⟨.inr ⟨U, by simp, h⟩, ?_⟩
    rintro T (hs | ⟨N, hN, hs⟩)
    · exact .inl hs
    · exact .inr ⟨N, by simp [hN], hs⟩
  unfold explore
  split
  · exact hM _ subset_rfl
  · next C hC => exact hU _ ((shrink_subset ..).trans (s.check_unsat hC).1)
  · next T hT => exact hM _ ((s.check_sat hT).1.trans (subset_grow ..))
  · exact hU _ subset_rfl

/-- Number of unexplored subsets; decreases in every iteration. -/
def Map.remaining (m : Map n) : ℕ := (Finset.univ.filter fun S => ¬ m.Explored S).card

theorem remaining_explore_lt (s : Solver n) (b : Bias) {m : Map n} {S : Finset (Fin n)}
    (h : ¬ m.Explored S) : (explore s b m S).remaining < m.remaining := by
  obtain ⟨h1, h2⟩ := explored_explore s b m S
  apply Finset.card_lt_card
  refine (Finset.ssubset_iff_of_subset fun T hT => ?_).2 ⟨S, ?_, ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
    exact fun hm => hT (h2 T hm)
  · simpa using h
  · simpa using h1

def loop (s : Solver n) (b : Bias) (m : Map n) : Map n :=
  match _h : m.nextSeed b with
  | none => m
  | some S => loop s b (explore s b m S)
termination_by m.remaining
decreasing_by exact remaining_explore_lt s b (Map.nextSeed_some _h).1

/-- MARCO. Results are listed most recent first. -/
def marco (s : Solver n) (b : Bias := .high) : Map n := loop s b ⟨[], []⟩

structure Map.Valid (s : Solver n) (m : Map n) : Prop where
  mss : ∀ M ∈ m.mss, IsMSS s M
  mus : ∀ U ∈ m.mus, IsMUS s U
  mss_nodup : m.mss.Nodup
  mus_nodup : m.mus.Nodup

theorem Map.Valid.explore {s : Solver n} {b : Bias} {m : Map n} {S : Finset (Fin n)}
    (hm : m.Valid s) (hS : m.IsSeed b S) : (explore s b m S).Valid s := by
  have addM : ∀ M, S ⊆ M → IsMSS s M → (⟨M :: m.mss, m.mus⟩ : Map n).Valid s := by
    intro M hs hM
    refine ⟨?_, hm.mus, List.nodup_cons.2 ⟨fun h => hS.1 (.inl ⟨M, h, hs⟩), hm.mss_nodup⟩,
      hm.mus_nodup⟩
    intro N hN
    rcases List.mem_cons.1 hN with rfl | hN
    exacts [hM, hm.mss N hN]
  have addU : ∀ U, U ⊆ S → IsMUS s U → (⟨m.mss, U :: m.mus⟩ : Map n).Valid s := by
    intro U hs hU
    refine ⟨hm.mss, ?_, hm.mss_nodup,
      List.nodup_cons.2 ⟨fun h => hS.1 (.inr ⟨U, h, hs⟩), hm.mus_nodup⟩⟩
    intro N hN
    rcases List.mem_cons.1 hN with rfl | hN
    exacts [hU, hm.mus N hN]
  unfold MUSes.explore
  split
  · next T hT =>
    refine addM S subset_rfl (isMSS_of_insert (s.mono (s.check_sat hT).1 (s.check_sat hT).2) ?_)
    intro i hi hsat
    rcases hS.2 _ (Finset.ssubset_insert hi) with ⟨M, hM, hs⟩ | ⟨U, hU, hs⟩
    · exact hS.1 (.inl ⟨M, hM, (Finset.subset_insert _ _).trans hs⟩)
    · exact (hm.mus U hU).1 (s.mono hs hsat)
  · next C hC =>
    obtain ⟨hCs, hCu⟩ := s.check_unsat hC
    obtain ⟨h1, h2⟩ := shrink_spec hm.mss (List.finRange n) C hCu
    exact addU _ ((shrink_subset ..).trans hCs)
      (isMUS_of_erase h1 fun i hi => h2 i (List.mem_finRange i) hi)
  · next T hT =>
    obtain ⟨hTs, hTsat⟩ := s.check_sat hT
    obtain ⟨h1, h2⟩ := grow_spec hm.mus (List.finRange n) T hTsat
    exact addM _ (hTs.trans (subset_grow ..))
      (isMSS_of_insert h1 fun i hi => h2 i (List.mem_finRange i) hi)
  · next C hC =>
    obtain ⟨hCs, hCu⟩ := s.check_unsat hC
    refine addU S subset_rfl (isMUS_of_erase (fun h => hCu (s.mono hCs h)) ?_)
    intro i hi
    rcases hS.2 _ (Finset.erase_ssubset hi) with ⟨M, hM, hs⟩ | ⟨U, hU, hs⟩
    · exact s.mono hs (hm.mss M hM).1
    · exact absurd (.inr ⟨U, hU, hs.trans (Finset.erase_subset _ _)⟩) hS.1

theorem loop_spec (s : Solver n) (b : Bias) (m : Map n) (hm : m.Valid s) :
    (loop s b m).Valid s ∧ ∀ S, (loop s b m).Explored S := by
  induction m using loop.induct (s := s) (b := b) with
  | case1 m h =>
    rw [loop]
    split
    · exact ⟨hm, Map.nextSeed_none h⟩
    · simp_all
  | case2 m S h ih =>
    rw [loop]
    split
    · simp_all
    · next S' h' =>
      obtain rfl : S = S' := by simpa [h] using h'
      exact ih (hm.explore (Map.nextSeed_some h))

theorem marco_valid (s : Solver n) (b : Bias) : (marco s b).Valid s :=
  (loop_spec s b _ ⟨by simp, by simp, by simp, by simp⟩).1

/-- **Soundness and completeness for MUSes**: MARCO lists exactly the MUSes. -/
theorem mem_marco_mus (s : Solver n) (b : Bias) (S : Finset (Fin n)) :
    S ∈ (marco s b).mus ↔ IsMUS s S := by
  obtain ⟨hv, he⟩ := loop_spec s b ⟨[], []⟩ ⟨by simp, by simp, by simp, by simp⟩
  refine ⟨hv.mus S, fun hS => ?_⟩
  rcases he S with ⟨M, hM, hs⟩ | ⟨U, hU, hs⟩
  · exact absurd (s.mono hs (hv.mss M hM).1) hS.1
  · obtain rfl : U = S := Finset.Subset.antisymm hs (hS.2 (hv.mus U hU).1 hs)
    exact hU

/-- **Soundness and completeness for MSSes**: MARCO lists exactly the MSSes. -/
theorem mem_marco_mss (s : Solver n) (b : Bias) (S : Finset (Fin n)) :
    S ∈ (marco s b).mss ↔ IsMSS s S := by
  obtain ⟨hv, he⟩ := loop_spec s b ⟨[], []⟩ ⟨by simp, by simp, by simp, by simp⟩
  refine ⟨hv.mss S, fun hS => ?_⟩
  rcases he S with ⟨M, hM, hs⟩ | ⟨U, hU, hs⟩
  · obtain rfl : S = M := Finset.Subset.antisymm hs (hS.2 (hv.mss M hM).1 hs)
    exact hM
  · exact absurd (s.mono hs hS.1) (hv.mus U hU).1

/-- Nothing is listed twice. -/
theorem marco_nodup (s : Solver n) (b : Bias) :
    (marco s b).mus.Nodup ∧ (marco s b).mss.Nodup :=
  ⟨(marco_valid s b).mus_nodup, (marco_valid s b).mss_nodup⟩

end MUSes
