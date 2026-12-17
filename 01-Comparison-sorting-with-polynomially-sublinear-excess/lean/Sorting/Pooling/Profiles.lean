module

public import Sorting.Pooling.Word

@[expose] public section

/-!
# Normalization of the kernels and the expectations used to request a slot
-/

namespace Sorting.Pooling.Fold
open Finset

noncomputable section


open scoped Classical

def average {h : ℝ} (n : Noise h) (w : ℝ → ℝ) := (∑ e ∈ n.points, w e)/n.points.card

variable {Z h : ℝ} {j : ℕ}

theorem average_unit {n : Noise h} {w : ℝ → ℝ} (hw : ∀ e ∈ n.points, In01 (w e)) :
    In01 (average n w) := by
  have he := sum_le_size (s := n.points) (fun e he => (hw e he).2)
  exact ⟨div_nonneg (sum_nonneg fun _ he => (hw _ he).1) n.count.le,
    (div_le_one n.count).mpr (by rw [mul_one] at he;exact he)⟩

def init (a : Tile h) : Label h 0 := (fun _ => true,a)
theorem init_eq (u : Label h 0) : init u.2 = u :=
  Prod.ext (Subsingleton.elim _ _) rfl

namespace Setup
variable (s : Setup Z h)

def parts (s : Setup Z h) (p : Start h) :=
  scatter (range (depth p)) (fun j => init (s.out p j)) (fun _ => 1/(depth p:ℝ))

theorem parts_kernel : Kernel s.parts := by
  intro a
  apply scatter_cap _ (fun _ _ => by positivity)
  rw [sum_const,nsmul_eq_mul,card_range,mul_one_div,depth,div_self (bins_p _).ne']

theorem parts_cover : quotaAt (h := h) Z 0 ≤ move s.second s.parts := by
  intro u
  have he (a : Start h) : s.divide a u.2 = s.parts a u := by
    unfold divide parts scatter
    apply sum_congr rfl
    intro i _
    have hh : init (s.out a i) = u ↔ s.out a i = u.2 := by
      exact ⟨fun hv => congrArg Prod.snd hv,fun hv => by rw [hv,init_eq]⟩
    by_cases hi : s.out a i = u.2
    · rw [ite_eq_left hi,ite_eq_left (hh.mpr hi)]
    · rw [ite_eq_right hi,ite_eq_right (mt hh.mp hi)]
  rw [quotaAt,pow_zero,one_mul]
  exact (s.pool u.2).trans_eq (sum_congr rfl (fun a _ => by rw [he]))

include s in
theorem quota_cap (n : Noise h) (hj : j ≤ 6) :
    Capped (quotaAt (h := h) Z j) (1/16) := by
  induction j with
  | zero => exact s.parts_kernel.transfer s.second_cap s.parts_cover (s.quota_nn hj)
  | succ j ih =>
    exact (s.route_kernel n j).transfer (ih (by omega)) (s.route_covers n hj) (s.quota_nn hj)

def expected (s : Setup Z h) (n : Noise h) (j : ℕ) (a : Label h j) (w : Label h (j+1) → ℝ)
    (b : Bool) := average n (fun e => w (s.next j a (b,e)))

theorem route_price (n : Noise h) (j : ℕ) (a : Label h j) (w : Label h (j+1) → ℝ) :
    value w (s.route n j a) = prob*(s.expected n j a w true+s.expected n j a w false) := by
  rw [route,scatter_value,sum_product,Fintype.sum_bool,expected,expected,average,average,
    ←mul_sum,←mul_sum]
  ring

theorem quota_valid {a : Label h j} (ha : 0 < quotaAt Z j a) : On Z j a.2 :=
  goal_on (pos_of_mul_pos_right ha (pow_nonneg prob_pos.le _))

theorem fresh_point (hj : j+1 ≤ 6) (n : Noise h) {a : Label h j} (ha : On Z j a.2)
    (b : Bool) {e : ℝ} (he : e ∈ n.points) :
    let v := (s.next j a (b,e)).2
    v.2.1.x = a.2.2.1.x + drift b j a.2.2.2.x e ∧
    v.2.2.x = a.2.2.2.x + jump b j e := by
  have hc := ha.1.range
  have hl := ha.2.range s.scale
  have ht : |a.2.2.2.x| ≤ 1/10^7 := by rw [abs_of_pos (ha.2.pos s.scale)];linarith
  obtain ⟨hc₁,hc₂⟩ := abs_le.mp (drift_tiny b j (n.small e he) ht)
  obtain ⟨hl₁,hl₂⟩ := abs_le.mp (jump_tiny b hj (n.small e he))
  exact ⟨Pt.put_ok s.hp (by linarith only [hc.1,hc₁]) (by linarith only [hc.2,hc₂])
    (a.2.2.1.aligned.add (drift_lattice b hj a.2.2.2.aligned (n.aligned _ he))),
    Pt.put_ok s.wp (by linarith only [hl.1,hl₁]) (by linarith only [hl.2,hl₂])
      (a.2.2.2.aligned.add (jump_lattice b j (n.aligned _ he)))⟩

end Setup

end
end Sorting.Pooling.Fold
