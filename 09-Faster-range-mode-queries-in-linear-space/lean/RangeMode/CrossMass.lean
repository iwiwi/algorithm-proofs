module

public import RangeMode.CrossRoute

@[expose] public section

namespace RangeMode.Cross
open Probe Packed Thin Digits Deep

def countHot (m : Nat) (x : Strip) := total m fun i => bit (x i).hot

theorem sparse_hot {m : Nat} {x y : Strip} (hx : Ordered m x) (hy : Ordered m y) :
    total m (fun i => total m (fun j => bit (rare (x i) (y j)))) ≤ countHot m x+countHot m y := by
  let d := fun i j => bit (decide ((x i).id = (y j).id))
  apply Nat.le_trans (m := total m (fun i => total m (fun j =>
    bit (x i).hot*d i j+bit (y j).hot*d i j)))
  · apply total_le; intro i _
    apply total_le; intro j _
    by_cases h : (x i).id = (y j).id
    · cases he : (x i).hot <;> cases hf : (y j).hot <;> simp [d,rare,h,bit,he,hf]
    · simp [d,rare,h,bit]
  simp only [total_add]
  apply Nat.add_le_add
  · apply total_le; intro i _
    rw [total_scale]
    have hh : total m (d i) ≤ 1 := by
      apply total_single
      intro j hj k hk hj' hk'
      exact hy.inj hj hk ((of_decide_eq_true hj').symm.trans (of_decide_eq_true hk'))
    exact Nat.le_trans (Nat.mul_le_mul_left _ hh) (Nat.le_of_eq (Nat.mul_one _))
  · rw [total_flip]
    apply total_le; intro j _
    rw [total_scale]
    have hh : total m (fun i => d i j) ≤ 1 := by
      apply total_single
      intro i hi k hk hi' hk'
      exact hx.inj hi hk ((of_decide_eq_true hi').trans (of_decide_eq_true hk').symm)
    exact Nat.le_trans (Nat.mul_le_mul_left _ hh) (Nat.le_of_eq (Nat.mul_one _))

namespace Spec

def visit (s : Spec) (x y : Strip) (k : Nat) (f : Nat → Nat → Nat) :=
  let p := s.pos x y k
  if s.live p then f p.1 p.2 else 0

def pieces (s : Spec) (x y : Strip) (f : Point → Point → Nat) (i j : Nat) :=
  s.box (s.sliceAt x i) (s.sliceAt y j) f

theorem once (s : Spec) (x y : Strip) (f : Nat → Nat → Nat) :
    total s.span (fun k => s.visit x y k f) ≤ total s.B (fun i => total s.B (f i)) := by
  let a := fun k i j => f i j*bit (decide (k = i+j))
  apply Nat.le_trans (m := total s.span (fun k => total s.B (fun i => total s.B (a k i))))
  · apply total_le; intro k _
    dsimp only [visit]; split
    · rename_i h
      have he := live_pos h
      obtain ⟨hi,hj⟩ := of_decide_eq_true h
      apply Nat.le_trans _ (one_term hi (fun i => total s.B (a k i)))
      apply Nat.le_trans _ (one_term hj (a k _))
      simp [a,he,bit]
    · exact Nat.zero_le _
  rw [total_flip]
  apply total_le; intro i _
  rw [total_flip]
  apply total_le; intro j _
  simp only [a,total_scale]
  have hh : total s.span (fun k => bit (decide (k = i+j))) ≤ 1 := by
    apply total_single
    intro u _ v _ hu hv
    exact (of_decide_eq_true hu).trans (of_decide_eq_true hv).symm
  exact Nat.le_trans (Nat.mul_le_mul_left _ hh) (Nat.le_of_eq (Nat.mul_one _))

theorem mass (s : Spec) (x y : Strip) (f : Point → Point → Nat) :
    total s.B (fun i => total s.B (s.pieces x y f i)) =
    total s.m (fun i => total s.m (fun j => f (x i) (y j))) := by
  rw [m,Corner.grid_total]
  apply total_congr; intro i _
  simp only [Corner.grid_total]
  rw [total_flip]; rfl

def hotStep (s : Spec) (x y : Strip) (k : Nat) :=
  s.visit x y k (s.pieces x y (fun a b => bit (rare a b)))

def loss (s : Spec) (z t : Nat) (x y : Strip) (k : Nat) :=
  s.visit x y k (s.pieces x y (s.risk z t))

def faults (s : Spec) (z t : Nat) (x y : Strip) := total s.span (s.loss z t x y)

theorem hot_sum {s : Spec} {x y : Strip} (hx : Ordered s.m x) (hy : Ordered s.m y) :
    total s.span (s.hotStep x y) ≤ countHot s.m x + countHot s.m y := by
  unfold hotStep
  apply Nat.le_trans (s.once x y _)
  rw [mass]; exact sparse_hot hx hy

theorem faults_rate {s : Spec} {t : Nat} {x y : Strip}
    (ha : ∀ i < s.m, (x i).id ≤ s.C ∧ (x i).rank+t+s.U ≤ s.C)
    (hb : ∀ j < s.m, (y j).id ≤ s.C ∧ (y j).rank ≤ s.C) :
    total s.N (fun z => s.faults z t x y) ≤ s.span*(s.w*(s.w*((s.U+2)*(14*s.C)))) := by
  unfold faults
  rw [total_flip]
  apply total_bound; intro k _
  by_cases hv : s.live (s.pos x y k)
  · obtain ⟨hi,hj⟩ := of_decide_eq_true hv
    simp only [loss,visit,hv,ite_true,pieces]
    exact box_rate (fun _ hu => ha _ (pair_lt hi hu)) (fun _ hu => hb _ (pair_lt hj hu))
  · simp [loss,visit,hv,total_const]

end Spec

end RangeMode.Cross
