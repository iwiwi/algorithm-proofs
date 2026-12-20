module

public import Interval.ScratchStep

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

namespace Scratch

open Storage (after entry Account)

def acquired (x : Config τ .finished) : Nat → Nat
  | 0 => scratch x
  | n+1 => acquired x n + reserve (after x n)

def released (x : Config τ .finished) : Nat → Nat
  | 0 => 0
  | n+1 => released x n + free (after x n)

theorem totals (x : Config τ .finished) (n : Nat) :
    acquired x n = scratch (after x n) + released x n ∧
    acquired x n + debt x ≤ scratch x + 7*n + debt (after x n) := by
  induction n with
  | zero => simp [acquired,released,after]
  | succ i ih =>
    obtain ⟨a,_,b⟩ := equation (after x i)
    rw [show next (program τ) (after x i) = after x (i+1) from rfl] at a b
    rw [acquired,released]
    omega

variable {w : Params} {a : Action τ} {r : Result (State τ)} {v : Done τ}
  {c : Storage.Banks τ} {t h d : Nat}

theorem start_size (w : Params) (a : Action τ) :
    scratch (entry w a) = 1+debt (entry w a) := by cases a <;> rfl

theorem end_size (v : Done τ) : scratch (.halt v : Config τ .finished) = 0 ∧ debt (.halt v : Config τ .finished) = 0 :=
  ⟨rfl,rfl⟩

/-- No scratch liability crosses a transaction. In particular setup
does not leave an unpaid list copy or an abandoned plan. -/
theorem complete (p : Account w a r v c t h d) :
    let x := entry w a
    acquired x t = released x t ∧ acquired x t ≤ 1+7*t := by
  have e := totals (entry w a) t
  rw [p.path.endAt,(end_size v).1,(end_size v).2] at e
  have := start_size w a
  omega

theorem peak (p : Account w a r v c t h d) {i : Nat} (le : i ≤ t) :
    scratch (after (entry w a) i) ≤ h := by
  rcases Nat.eq_or_lt_of_le le with rfl | lt
  · rw [p.path.endAt,(end_size v).1]
    exact Nat.zero_le _
  · obtain ⟨_,_,_,_,size⟩ := p.path.inside lt
    exact size

theorem overlap (p : Account w a r v c t h d) {i : Nat} (lt : i < t) :
    let z := after (entry w a) i
    scratch z + reserve z ≤ h+4 := by
  have prior := peak p (Nat.le_of_lt lt)
  have next := peak p (show i+1 ≤ t from lt)
  have size := (equation (after (entry w a) i)).2.1
  rw [after] at next
  omega

end Scratch
end Engine
end Interval.Live
