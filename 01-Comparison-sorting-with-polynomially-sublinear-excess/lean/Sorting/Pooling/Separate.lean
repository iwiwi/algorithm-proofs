module

public import Sorting.Pooling.Cut

@[expose] public section

/-!
# Separation with a running fee per block
-/

namespace Sorting.Pooling
open Finset

noncomputable section

open Box

def pace : ℝ := 41/40
def work (d : ℕ) := 40*(pace^d-1)
def bias (q w : ℝ) := q+5*w/4

@[simp] theorem work_zero : work 0 = 0 := by norm_num [work]
theorem work_next (d : ℕ) : work (d+1) = 1+pace*work d := by
  unfold work
  rw [pow_succ']
  generalize pace^d = x
  unfold pace
  ring
@[simp] theorem work_one : work 1 = 1 := by rw [work_next,work_zero,mul_zero,add_zero]
theorem work_nn (d : ℕ) : 0 ≤ work d :=
  mul_nonneg (by norm_num) (sub_nonneg.mpr (one_le_pow₀ (by norm_num [pace])))
theorem blocks_le (d : ℕ) : (d:ℝ) ≤ work d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.cast_succ,work_next]
    have he : 1 ≤ pace := by norm_num [pace]
    linarith only [ih,le_mul_of_one_le_left (work_nn d) he]

structure Isolated (A B : Box) (q w : ℝ) (k d n : ℕ) : Prop where
  count : d ≤ k
  depth : n ≤ 2*d
  keep : A.Retain B (25^d)
  cost : (n:ℝ) + lg (B.wx*B.wy) - lg A.area + w*work d ≤ 12*q+9*w

variable {Ω Q : Type} {f : Ω → Q → Bool} {P : Ω → Prop} {x y : Ω → ℝ}
  {A : Box} {q w : ℝ} {k : ℕ}

theorem erase (hP : ∀ ω, P ω → A.Has (x ω) (y ω))
    (hq : 0 < q) (hw : 0 ≤ w) (h : 1/7 ≤ bias q w) :
    Game f P (fun ω (out : Box × ℕ) n =>
      out.1.Has (x ω) (y ω) ∧ Isolated A out.1 q w k out.2 n) := by
  apply Game.done (A,0)
  intro ω hω
  refine ⟨hP ω hω,Nat.zero_le _,le_rfl,⟨A.inside_refl,by simp,by simp⟩,?_⟩
  simp only [Nat.cast_zero,zero_add,work_zero,mul_zero,add_zero]
  unfold bias at h
  linarith only [A.forget,hq,hw,h]

theorem isolate_aux (cx : Cuts f P x) (cy : Cuts f P y)
    (hP : ∀ ω, P ω → A.Has (x ω) (y ω))
    (hq : 0 < q) (hw : 0 ≤ w) (k : ℕ) (hk : 1/7 ≤ q*ratio^k) :
    Game f P (fun ω (out : Box × ℕ) n =>
      out.1.Has (x ω) (y ω) ∧ Isolated A out.1 q w k out.2 n) := by
  induction k generalizing A q w P with
  | zero =>
    rw [pow_zero,mul_one] at hk
    exact erase hP hq hw (by unfold bias;linarith)
  | succ k ih =>
    rcases le_total (1/7) (bias q w) with h|h
    · exact erase hP hq hw h
    have hb : 0 < bias q w := by unfold bias;positivity
    apply (precise cx cy hP hb h).bind
    intro B d
    by_cases hf : (d:ℝ)+lg B.area-lg A.area ≤ -bias q w
    · let P' : Ω → Prop := fun ω => P ω ∧ B.Has (x ω) (y ω) ∧
        A.Retain B 25 ∧ d ≤ 2 ∧ ((d:ℝ) + lg B.area - lg A.area ≤ -bias q w ∨
          (d:ℝ) + lg B.area - lg A.area ≤ 3*bias q w ∧ B.Separate)
      have hr : 1/7 ≤ (q*ratio)*ratio^k := by rw [mul_assoc,← pow_succ'];exact hk
      have g := ih (P := P') (A := B) (cx.restrict (fun _ h => h.1))
        (cy.restrict (fun _ h => h.1)) (fun _ h => h.2.1) (mul_pos hq ratio_pos)
        (mul_nonneg hw (by norm_num [pace] : 0 ≤ pace)) hr
      apply g.ret (fun u _ => (u.1,u.2+1))
      intro ω hω o n ho
      obtain ⟨hmem,he,hd,hkeep,hcost⟩ := ho
      have hk' := hω.2.2.2.1
      refine ⟨hmem,Nat.succ_le_succ he,by omega,?_,?_⟩
      · rw [pow_succ']
        exact hω.2.2.1.trans hkeep (by norm_num)
      · rw [Nat.cast_add,work_next]
        unfold pace ratio bias at *
        linarith only [hcost,hf,hw]
    · apply Game.done (B,1)
      intro ω hω
      obtain ⟨_,hmem,hkeep,hd,hor⟩ := hω
      obtain ⟨hcost,hsep⟩ := hor.resolve_left hf
      refine ⟨hmem,by omega,by omega,by simpa using hkeep,?_⟩
      rw [add_zero,← B.area_sep hsep,work_one]
      unfold bias at hcost
      linarith only [hcost,hq,hw]

theorem isolate (cx : Cuts f P x) (cy : Cuts f P y)
    (hP : ∀ ω, P ω → A.Has (x ω) (y ω))
    (hq : 0 < q) (hw : 0 ≤ w) :
    Game f P (fun ω (out : Box × ℕ) n =>
      out.1.Has (x ω) (y ω) ∧ Isolated A out.1 q w (fuel q) out.2 n) := by
  have he : Real.logb ratio (max 1 (1/q)) ≤ (fuel q:ℝ) := Nat.le_ceil _
  have hr := (Real.logb_le_iff_le_rpow ratio_gt (by positivity : 0 < max 1 (1/q))).mp he
  rw [Real.rpow_natCast] at hr
  have hs := (div_le_iff₀ hq).mp ((le_max_right _ _).trans hr)
  exact isolate_aux cx cy hP hq hw _ (by linarith only [hs])

end
end Sorting.Pooling
