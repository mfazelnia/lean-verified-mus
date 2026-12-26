import MUSes.Basic

/-! # Programs that ask a solver questions

MARCO is written as a `Prog`, so the same proved code can be answered by a Lean function (`eval`)
or by an external program such as Z3 (`runM`). -/

namespace MUSes

variable {n : ℕ} {α β : Type}

inductive Prog (n : ℕ) (α : Type) where
  | done (a : α)
  | ask (S : Finset (Fin n)) (k : Answer n → Prog n α)

namespace Prog

def bind : Prog n α → (α → Prog n β) → Prog n β
  | .done a, f => f a
  | .ask S k, f => .ask S fun a => (k a).bind f

/-- Answer the questions with a Lean function. -/
def eval (check : Finset (Fin n) → Answer n) : Prog n α → α
  | .done a => a
  | .ask S k => (k (check S)).eval check

/-- Answer the questions with effects, such as calling an external solver in `IO`. -/
def runM {m : Type → Type} [Monad m] (check : Finset (Fin n) → m (Answer n)) :
    Prog n α → m α
  | .done a => pure a
  | .ask S k => do (k (← check S)).runM check

/-- `p.Returns ok r`: some sequence of answers, each allowed by `ok`, makes `p` return `r`.
The solver need not answer the same question the same way twice. -/
def Returns (ok : Finset (Fin n) → Answer n → Prop) : Prog n α → α → Prop
  | .done a, r => a = r
  | .ask S k, r => ∃ a, ok S a ∧ (k a).Returns ok r

theorem returns_bind {ok : Finset (Fin n) → Answer n → Prop} {p : Prog n α}
    {f : α → Prog n β} {r : β} :
    (p.bind f).Returns ok r ↔ ∃ a, p.Returns ok a ∧ (f a).Returns ok r := by
  induction p with
  | done a => simp [bind, Returns]
  | ask S k ih =>
    simp only [bind, Returns, ih]
    constructor
    · rintro ⟨a, h, b, h1, h2⟩; exact ⟨b, ⟨a, h, h1⟩, h2⟩
    · rintro ⟨b, ⟨a, h, h1⟩, h2⟩; exact ⟨a, h, b, h1, h2⟩

theorem returns_eval {ok : Finset (Fin n) → Answer n → Prop}
    {check : Finset (Fin n) → Answer n} (h : ∀ S, ok S (check S)) (p : Prog n α) :
    p.Returns ok (p.eval check) := by
  induction p with
  | done a => rfl
  | ask S k ih => exact ⟨check S, h S, ih _⟩

end Prog

end MUSes
