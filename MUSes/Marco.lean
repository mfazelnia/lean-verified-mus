import MUSes.Map
import MUSes.Prog

/-! # MARCO: enumerate all MUSes and MSSes -/

namespace MUSes

variable {n : ℕ}

/-- Shrink an unsatisfiable set to an MUS. Skips the solver call when a known MSS already shows
that `i` is needed, and jumps to the core after a successful removal. -/
def shrink (mss : List (Finset (Fin n))) :
    List (Fin n) → Finset (Fin n) → Prog n (Finset (Fin n))
  | [], S => .done S
  | i :: is, S =>
    if i ∉ S ∨ ∃ M ∈ mss, S.erase i ⊆ M then shrink mss is S
    else .ask (S.erase i) fun
      | .sat _ => shrink mss is S
      | .unsat C => shrink mss is C

/-- Grow a satisfiable set to an MSS. Skips the solver call when a known MUS already shows that
`i` cannot be added, and jumps to the satisfied set after a successful addition. -/
def grow (mus : List (Finset (Fin n))) :
    List (Fin n) → Finset (Fin n) → Prog n (Finset (Fin n))
  | [], S => .done S
  | i :: is, S =>
    if i ∈ S ∨ ∃ U ∈ mus, U ⊆ insert i S then grow mus is S
    else .ask (insert i S) fun
      | .sat T => grow mus is T
      | .unsat _ => grow mus is S

theorem shrink_spec {P : Constraints n} {mss : List (Finset (Fin n))}
    (hmss : ∀ M ∈ mss, IsMSS P M) (is : List (Fin n)) (S : Finset (Fin n)) (h : ¬ P.Sat S)
    {R : Finset (Fin n)} (hR : (shrink mss is S).Returns P.Correct R) :
    R ⊆ S ∧ ¬ P.Sat R ∧ ∀ i ∈ is, i ∈ R → P.Sat (R.erase i) := by
  induction is generalizing S with
  | nil => cases hR; simpa using h
  | cons i is ih =>
    -- if `i` is needed in `S`, it is needed in whatever `S` shrinks to
    have keep : (i ∈ S → P.Sat (S.erase i)) → (shrink mss is S).Returns P.Correct R →
        R ⊆ S ∧ ¬ P.Sat R ∧ ∀ j ∈ i :: is, j ∈ R → P.Sat (R.erase j) := by
      intro hi hR
      obtain ⟨a, b, c⟩ := ih S h hR
      refine ⟨a, b, fun j hj hjR => ?_⟩
      rcases List.mem_cons.1 hj with rfl | hj
      · exact P.mono (Finset.erase_subset_erase _ a) (hi (a hjR))
      · exact c j hj hjR
    unfold shrink at hR
    split at hR
    · next hc =>
      refine keep (fun hi => ?_) hR
      obtain ⟨M, hM, hs⟩ := hc.resolve_left (not_not.2 hi)
      exact P.mono hs (hmss M hM).1
    · obtain ⟨ans, hans, hR⟩ := hR
      cases ans with
      | sat T => exact keep (fun _ => P.mono hans.1 hans.2) hR
      | unsat C =>
        obtain ⟨a, b, c⟩ := ih C hans.2 hR
        refine ⟨a.trans (hans.1.trans (Finset.erase_subset _ _)), b, fun j hj hjR => ?_⟩
        rcases List.mem_cons.1 hj with rfl | hj
        · exact absurd (hans.1 (a hjR)) (Finset.notMem_erase _ _)
        · exact c j hj hjR

theorem grow_spec {P : Constraints n} {mus : List (Finset (Fin n))}
    (hmus : ∀ U ∈ mus, IsMUS P U) (is : List (Fin n)) (S : Finset (Fin n)) (h : P.Sat S)
    {R : Finset (Fin n)} (hR : (grow mus is S).Returns P.Correct R) :
    S ⊆ R ∧ P.Sat R ∧ ∀ i ∈ is, i ∉ R → ¬ P.Sat (insert i R) := by
  induction is generalizing S with
  | nil => cases hR; simpa using h
  | cons i is ih =>
    have keep : (i ∉ S → ¬ P.Sat (insert i S)) → (grow mus is S).Returns P.Correct R →
        S ⊆ R ∧ P.Sat R ∧ ∀ j ∈ i :: is, j ∉ R → ¬ P.Sat (insert j R) := by
      intro hi hR
      obtain ⟨a, b, c⟩ := ih S h hR
      refine ⟨a, b, fun j hj hjR => ?_⟩
      rcases List.mem_cons.1 hj with rfl | hj
      · exact fun hsat => hi (fun hjS => hjR (a hjS))
          (P.mono (Finset.insert_subset_insert _ a) hsat)
      · exact c j hj hjR
    unfold grow at hR
    split at hR
    · next hc =>
      refine keep (fun hi hsat => ?_) hR
      obtain ⟨U, hU, hs⟩ := hc.resolve_left hi
      exact (hmus U hU).1 (P.mono hs hsat)
    · obtain ⟨ans, hans, hR⟩ := hR
      cases ans with
      | sat T =>
        obtain ⟨a, b, c⟩ := ih T hans.2 hR
        refine ⟨(Finset.subset_insert _ _).trans (hans.1.trans a), b, fun j hj hjR => ?_⟩
        rcases List.mem_cons.1 hj with rfl | hj
        · exact absurd (a (hans.1 (Finset.mem_insert_self _ _))) hjR
        · exact c j hj hjR
      | unsat C => exact keep (fun _ hsat => hans.2 (P.mono hans.1 hsat)) hR

/-- What one iteration finds. -/
inductive Found (n : ℕ) where
  | mss (M : Finset (Fin n))
  | mus (U : Finset (Fin n))

def Map.add (m : Map n) : Found n → Map n
  | .mss M => ⟨M :: m.mss, m.mus⟩
  | .mus U => ⟨m.mss, U :: m.mus⟩

/-- Blocking `r` marks `S` as explored. -/
def Found.Covers (S : Finset (Fin n)) : Found n → Prop
  | .mss M => S ⊆ M
  | .mus U => U ⊆ S

instance (S : Finset (Fin n)) (r : Found n) : Decidable (r.Covers S) := by
  cases r <;> unfold Found.Covers <;> infer_instance

def Found.Correct (P : Constraints n) : Found n → Prop
  | .mss M => IsMSS P M
  | .mus U => IsMUS P U

/-- Turn a seed, and the solver's answer about it, into an MSS or MUS.
With maximal seeds a satisfiable seed is already an MSS; with minimal seeds an unsatisfiable
seed is already an MUS. -/
def explore (b : Bias) (m : Map n) (S : Finset (Fin n)) : Answer n → Prog n (Found n)
  | .sat T =>
    match b with
    | .high => .done (.mss S)
    | .low => (grow m.mus (List.finRange n) T).bind fun M => .done (.mss M)
  | .unsat C =>
    match b with
    | .high => (shrink m.mss (List.finRange n) C).bind fun U => .done (.mus U)
    | .low => .done (.mus S)

/-- Number of unexplored subsets; decreases in every iteration. -/
def Map.remaining (m : Map n) : ℕ := (Finset.univ.filter fun S => ¬ m.Explored S).card

theorem remaining_add_lt {m : Map n} {S : Finset (Fin n)} {r : Found n}
    (h : ¬ m.Explored S) (hr : r.Covers S) : (m.add r).remaining < m.remaining := by
  have mono : ∀ T, m.Explored T → (m.add r).Explored T := by
    rintro T (⟨N, hN, hs⟩ | ⟨N, hN, hs⟩) <;> cases r
    · exact .inl ⟨N, List.mem_cons_of_mem _ hN, hs⟩
    · exact .inl ⟨N, hN, hs⟩
    · exact .inr ⟨N, hN, hs⟩
    · exact .inr ⟨N, List.mem_cons_of_mem _ hN, hs⟩
  have new : (m.add r).Explored S := by
    cases r with
    | mss M => exact .inl ⟨M, List.mem_cons_self, hr⟩
    | mus U => exact .inr ⟨U, List.mem_cons_self, hr⟩
  apply Finset.card_lt_card
  refine (Finset.ssubset_iff_of_subset fun T hT => ?_).2 ⟨S, ?_, ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
    exact fun hm => hT (mono T hm)
  · simpa using h
  · simpa using new

/-- The main loop. The `Covers` test can only fail if the solver answered incorrectly
(see `explore_spec`); it lets Lean accept termination without assuming correct answers. -/
def loop (b : Bias) (m : Map n) : Prog n (Map n) :=
  match _h : m.nextSeed b with
  | none => .done m
  | some S =>
    .ask S fun a => (explore b m S a).bind fun r =>
      if _hr : r.Covers S then loop b (m.add r) else .done m
termination_by m.remaining
decreasing_by exact remaining_add_lt (Map.nextSeed_some _h).1 _hr

/-- MARCO, for any solver. Results are listed most recent first. -/
def marcoProg (n : ℕ) (b : Bias) : Prog n (Map n) := loop b ⟨[], []⟩

/-- MARCO with a solver written in Lean. -/
def marco (s : Solver n) (b : Bias := .high) : Map n := (marcoProg n b).eval s.check

structure Map.Valid (P : Constraints n) (m : Map n) : Prop where
  mss : ∀ M ∈ m.mss, IsMSS P M
  mus : ∀ U ∈ m.mus, IsMUS P U
  mss_nodup : m.mss.Nodup
  mus_nodup : m.mus.Nodup

theorem Map.Valid.add {P : Constraints n} {m : Map n} {S : Finset (Fin n)} {r : Found n}
    (hm : m.Valid P) (hS : ¬ m.Explored S) (hc : r.Covers S) (hr : r.Correct P) :
    (m.add r).Valid P := by
  cases r with
  | mss M =>
    refine ⟨?_, hm.mus, List.nodup_cons.2 ⟨fun h => hS (.inl ⟨M, h, hc⟩), hm.mss_nodup⟩,
      hm.mus_nodup⟩
    intro N hN
    rcases List.mem_cons.1 hN with rfl | hN
    exacts [hr, hm.mss N hN]
  | mus U =>
    refine ⟨hm.mss, ?_, hm.mss_nodup,
      List.nodup_cons.2 ⟨fun h => hS (.inr ⟨U, h, hc⟩), hm.mus_nodup⟩⟩
    intro N hN
    rcases List.mem_cons.1 hN with rfl | hN
    exacts [hr, hm.mus N hN]

theorem explore_spec {P : Constraints n} {b : Bias} {m : Map n} {S : Finset (Fin n)}
    (hm : m.Valid P) (hS : m.IsSeed b S) {a : Answer n} (ha : P.Correct S a) {r : Found n}
    (hr : (explore b m S a).Returns P.Correct r) : r.Covers S ∧ r.Correct P := by
  cases a with
  | sat T =>
    obtain ⟨hTs, hT⟩ := ha
    cases b with
    | high =>
      cases hr
      refine ⟨Finset.Subset.refl S, isMSS_of_insert (P.mono hTs hT) fun i hi hsat => ?_⟩
      rcases hS.2 _ (Finset.ssubset_insert hi) with ⟨M, hM, hs⟩ | ⟨U, hU, hs⟩
      · exact hS.1 (.inl ⟨M, hM, (Finset.subset_insert _ _).trans hs⟩)
      · exact (hm.mus U hU).1 (P.mono hs hsat)
    | low =>
      obtain ⟨M, hM, hr⟩ := Prog.returns_bind.1 hr
      cases hr
      obtain ⟨h1, h2, h3⟩ := grow_spec hm.mus _ T hT hM
      exact ⟨hTs.trans h1, isMSS_of_insert h2 fun i hi => h3 i (List.mem_finRange i) hi⟩
  | unsat C =>
    obtain ⟨hCs, hC⟩ := ha
    cases b with
    | high =>
      obtain ⟨U, hU, hr⟩ := Prog.returns_bind.1 hr
      cases hr
      obtain ⟨h1, h2, h3⟩ := shrink_spec hm.mss _ C hC hU
      exact ⟨h1.trans hCs, isMUS_of_erase h2 fun i hi => h3 i (List.mem_finRange i) hi⟩
    | low =>
      cases hr
      refine ⟨Finset.Subset.refl S, isMUS_of_erase (fun h => hC (P.mono hCs h)) fun i hi => ?_⟩
      rcases hS.2 _ (Finset.erase_ssubset hi) with ⟨M, hM, hs⟩ | ⟨U, hU, hs⟩
      · exact P.mono hs (hm.mss M hM).1
      · exact absurd (.inr ⟨U, hU, hs.trans (Finset.erase_subset _ _)⟩) hS.1

theorem loop_spec {P : Constraints n} {b : Bias} (m : Map n) (hm : m.Valid P) {r : Map n}
    (hr : (loop b m).Returns P.Correct r) : r.Valid P ∧ ∀ S, r.Explored S := by
  induction hk : m.remaining using Nat.strong_induction_on generalizing m with
  | _ k ih =>
    subst hk
    rw [loop] at hr
    split at hr
    · next h => cases hr; exact ⟨hm, Map.nextSeed_none h⟩
    · next S h =>
      have hS := Map.nextSeed_some h
      obtain ⟨a, ha, hr⟩ := hr
      obtain ⟨x, hx, hr⟩ := Prog.returns_bind.1 hr
      obtain ⟨hc, hx⟩ := explore_spec hm hS ha hx
      rw [dite_eq_left hc] at hr
      exact ih _ (remaining_add_lt hS.1 hc) _ (hm.add hS.1 hc hx) hr rfl

section AnySolver

/-! ## Any solver: if every answer was correct, the result is correct -/

variable {P : Constraints n} {b : Bias} {r : Map n}

theorem marcoProg_spec (h : (marcoProg n b).Returns P.Correct r) :
    r.Valid P ∧ ∀ S, r.Explored S :=
  loop_spec _ ⟨by simp, by simp, by simp, by simp⟩ h

/-- **Soundness and completeness for MUSes**: MARCO lists exactly the MUSes. -/
theorem mem_marcoProg_mus (h : (marcoProg n b).Returns P.Correct r) (S : Finset (Fin n)) :
    S ∈ r.mus ↔ IsMUS P S := by
  obtain ⟨hv, he⟩ := marcoProg_spec h
  refine ⟨hv.mus S, fun hS => ?_⟩
  rcases he S with ⟨M, hM, hs⟩ | ⟨U, hU, hs⟩
  · exact absurd (P.mono hs (hv.mss M hM).1) hS.1
  · obtain rfl : U = S := Finset.Subset.antisymm hs (hS.2 (hv.mus U hU).1 hs)
    exact hU

/-- **Soundness and completeness for MSSes**: MARCO lists exactly the MSSes. -/
theorem mem_marcoProg_mss (h : (marcoProg n b).Returns P.Correct r) (S : Finset (Fin n)) :
    S ∈ r.mss ↔ IsMSS P S := by
  obtain ⟨hv, he⟩ := marcoProg_spec h
  refine ⟨hv.mss S, fun hS => ?_⟩
  rcases he S with ⟨M, hM, hs⟩ | ⟨U, hU, hs⟩
  · obtain rfl : S = M := Finset.Subset.antisymm hs (hS.2 (hv.mss M hM).1 hs)
    exact hM
  · exact absurd (P.mono hs hS.1) (hv.mus U hU).1

end AnySolver

/-! ## Solvers proved correct in Lean: no assumption left -/

theorem marco_returns (s : Solver n) (b : Bias) :
    (marcoProg n b).Returns s.Correct (marco s b) := Prog.returns_eval s.correct _

theorem mem_marco_mus (s : Solver n) (b : Bias) (S : Finset (Fin n)) :
    S ∈ (marco s b).mus ↔ IsMUS s.toConstraints S := mem_marcoProg_mus (marco_returns s b) S

theorem mem_marco_mss (s : Solver n) (b : Bias) (S : Finset (Fin n)) :
    S ∈ (marco s b).mss ↔ IsMSS s.toConstraints S := mem_marcoProg_mss (marco_returns s b) S

/-- Nothing is listed twice. -/
theorem marco_nodup (s : Solver n) (b : Bias) :
    (marco s b).mus.Nodup ∧ (marco s b).mss.Nodup :=
  have hv := (marcoProg_spec (marco_returns s b)).1
  ⟨hv.mus_nodup, hv.mss_nodup⟩

end MUSes
