module
public import Reach.WordAction

@[expose] public section

/-! Every write to the bump-allocated area increments the pointer and preserves all earlier words. -/
namespace Reach.Word
open Model
variable {w s t u i j k n : Nat} {M N Q : Mem} {p : Code}
variable {f g : Block} {a b c : Nat} {op : BOp}
variable {lo a b c e i j p q r x0 y0 z0 : Nat} {x y z : Data} {d h : Term}

def Safe (w : Nat) (M : Mem) := ∀ i, M i < 2^w

theorem Safe.put (h : Safe w M) (i : Nat) (l : a < 2^w) : Safe w (Model.put M i a) := by
  intro j; unfold Model.put; split
  · exact l
  exact h _

theorem Exec.safe (e : Exec w s f M t N) (h : Safe w M) : Safe w N := by
  induction e with
  | skip => exact h
  | lit => exact h.put _ (Nat.mod_lt _ (Nat.pow_pos (by decide)))
  | load => exact h.put _ (h _)
  | save => exact h.put _ (h _)
  | «calc» => exact h.put _ (Nat.mod_lt _ (Nat.pow_pos (by decide)))
  | seq _ _ a b => exact b (a h)
  | yes _ _ _ _ a | no _ _ _ _ a | stop _ _ _ _ a => exact a h
  | again _ _ _ _ _ a b => exact b (a h)

theorem Act.safe (e : Act w s lo a f M N t) (h : Safe w M) : Safe w N :=
  e.budget.choose_spec.1.safe h

def push (i : Nat) := Block.save ptr i ;; inc ptr ptr

def issue (M : Mem) (x : Nat) := put (put M (M ptr) x) ptr (M ptr + 1)

theorem issue_ptr (M : Mem) (x : Nat) : issue M x ptr = M ptr + 1 := put_eq ..

theorem issue_at (g : Good w s lo M) (x : Nat) : issue M x (M ptr) = x := by
  have n : ptr < M ptr := Nat.le_trans g.regs g.floor
  rw [issue,put_ne (Nat.ne_of_lt n),put_eq]

theorem issue_keep (k : i ≠ ptr) (l : i < M ptr) (x : Nat) : issue M x i = M i := by
  rw [issue,put_ne (Ne.symm k),put_ne (Nat.ne_of_gt l)]

theorem push_action (g : Good w s lo M) (i0 : i < lo) (r : M ptr + 1 < s) (a : Nat) :
    Act w s lo a (push i) M (issue M (M i)) 2 := by
  let m := put M (M ptr) (M i)
  have u : ptr < lo := g.regs
  have t : first ≤ M ptr := Nat.le_trans g.regs g.floor
  have h : m ptr = M ptr := move_ptr t _ _
  have y : Good w s lo m := g.update t _
  have p : Exec w s (.save ptr i) M 1 m := .save (g.slot u) (g.slot i0) g.room
  have e := y.inc u u (by rwa [h])
  rw [h] at e
  have z : Good w s lo (issue M (M i)) := by
    have v : ptr < M ptr := t
    have w₀ : zero < M ptr := Nat.lt_trans (by decide : zero < ptr) v
    have w₁ : one < M ptr := Nat.lt_trans (by decide : one < ptr) v
    exact ⟨(issue_keep (by decide) w₀ _).trans g.zeroed,
      (issue_keep (by decide) w₁ _).trans g.unit,g.regs,
      by rw [issue_ptr]; exact Nat.le_succ_of_le g.floor,
      by rw [issue_ptr]; exact r,g.words⟩
  exact ⟨z,⟨by rw [issue_ptr]; omega,fun _ l b _ => issue_keep b l _⟩,_,.seq p e,Nat.le_refl _⟩

end Reach.Word
