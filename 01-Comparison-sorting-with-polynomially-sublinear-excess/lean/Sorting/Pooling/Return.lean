module

public import Sorting.Pooling.Motion

@[expose] public section

/-!
# Each output tag has a separate source for every possible displacement
-/

namespace Sorting.Pooling.Fold
open Finset

noncomputable section


structure Noise (h : ℝ) where
  points : Finset ℝ
  pos : points.Nonempty
  aligned : ∀ e ∈ points, Aligned (width h) e
  small : ∀ e ∈ points, |e| ≤ 1/10^22

variable {Z h e : ℝ} {j : ℕ} {a : Tile h}

theorem Noise.count (n : Noise h) : 0 < (n.points.card:ℝ) :=
  Nat.cast_pos.mpr (card_pos.mpr n.pos)

namespace Setup
variable (s : Setup Z h)

def forward (s : Setup Z h) (j : ℕ) (a : Tile h) (b : Bool) (e : ℝ) : Tile h :=
  (a.1,Pt.put s.hp (a.2.1.x + drift b j a.2.2.x e),
    Pt.put s.wp (a.2.2.x + jump b j e))

def invert (s : Setup Z h) (j : ℕ) (a : Tile h) (b : Bool) (e : ℝ) : Tile h :=
  (a.1,Pt.put s.hp (a.2.1.x - drift b j (a.2.2.x - jump b j e) e),
    Pt.put s.wp (a.2.2.x - jump b j e))

theorem return_l (ha : On Z (j+1) a) (hj : j+1 ≤ 6)
    (b : Bool) (n : Noise h) (he : e ∈ n.points) :
    (s.invert j a b e).2.2.x = a.2.2.x - jump b j e := by
  have hh := ha.2.range s.scale
  obtain ⟨h₁,h₂⟩ := abs_le.mp (jump_tiny b hj (n.small e he))
  exact Pt.put_ok s.wp (by linarith only [hh.1,h₂]) (by linarith only [hh.2,h₁])
    (a.2.2.aligned.sub (jump_lattice b j (n.aligned e he)))

include s in
theorem sweep (ha : On Z (j+1) a) (hj : j+1 ≤ 6)
    (b : Bool) (n : Noise h) (he : e ∈ n.points) :
    |drift b j (a.2.2.x - jump b j e) e| ≤ 1/10^6 := by
  have hh := ha.2.range s.scale
  obtain ⟨h₁,h₂⟩ := abs_le.mp (jump_tiny b hj (n.small e he))
  exact drift_tiny b j (n.small e he) (by
    rw [abs_le];constructor <;> linarith only [hh.1,hh.2,h₁,h₂])

theorem return_c (ha : On Z (j+1) a) (hj : j+1 ≤ 6)
    (b : Bool) (n : Noise h) (he : e ∈ n.points) :
    (s.invert j a b e).2.1.x = a.2.1.x - drift b j (a.2.2.x - jump b j e) e := by
  have hh := ha.1.range
  obtain ⟨h₁,h₂⟩ := abs_le.mp (sweep s ha hj b n he)
  have he' := n.aligned e he
  exact Pt.put_ok s.hp (by linarith only [hh.1,h₂]) (by linarith only [hh.2,h₁])
    (a.2.1.aligned.sub (drift_lattice b hj (a.2.2.aligned.sub (jump_lattice b j he')) he'))

theorem return_weight (ha : On Z (j+1) a) (hj : j+1 ≤ 6)
    (b : Bool) (n : Noise h) (he : e ∈ n.points) :
    goal Z (j+1) a ≤ goal Z j (s.invert j a b e) := by
  apply (s.goal_prev (d := s.invert j a b e) ha hj rfl _ _).2
  · rw [s.return_c ha hj b n he,sub_right_comm,sub_self,zero_sub,abs_neg]
    exact sweep s ha hj b n he
  · rw [s.return_l ha hj b n he,sub_right_comm,sub_self,zero_sub,abs_neg]
    exact jump_tiny b hj (n.small _ he)

theorem return_ok (ha : On Z (j+1) a) (hj : j+1 ≤ 6)
    (b : Bool) (n : Noise h) (he : e ∈ n.points) :
    s.forward j (s.invert j a b e) b e = a := by
  rw [forward,s.return_c ha hj b n he,s.return_l ha hj b n he,sub_add_cancel,sub_add_cancel]
  rw [Pt.ext s.hp (Pt.put_ok s.hp (a.2.1.nn s.hp) (a.2.1.lt s.hp) a.2.1.aligned),
    Pt.ext s.wp (Pt.put_ok s.wp (a.2.2.nn s.wp) (a.2.2.lt s.wp) a.2.2.aligned)]
  rfl

theorem return_inj (ha : On Z (j+1) a) (hj : j+1 ≤ 6) (b : Bool) (n : Noise h) :
    Set.InjOn (s.invert j a b) ↑n.points := by
  intro e he f hf hh
  have ht := congrArg (fun d : Tile h => d.2.2.x) hh
  rw [s.return_l ha hj b n he,s.return_l ha hj b n hf] at ht
  exact jump_inj _ _ (sub_right_inj.mp ht)

end Setup

end
end Sorting.Pooling.Fold
