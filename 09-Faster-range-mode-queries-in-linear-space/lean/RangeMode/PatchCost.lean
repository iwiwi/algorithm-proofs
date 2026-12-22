module

public import RangeMode.Layers

@[expose] public section

namespace RangeMode.Patch
open Probe

theorem hard_size (E : List Nat) (q pad : Nat) :
    (hard E q pad).length = (hard E q 0).length + pad := by
  simp [hard,Nat.add_assoc]

theorem hard_small (E : List Nat) (q pad z : Nat) (hz : z ∈ hard E q pad) :
    z < (hard E q pad).length := by
  have hk : keys E ≤ (hard E q pad).length := by
    have := core_length E
    simp only [hard,List.length_append]
    omega
  apply Nat.lt_of_lt_of_le _ hk
  by_cases he : z < keys E
  · exact he
  have h0 : z ≠ 0 := by have := keys_pos E; omega
  have hp := List.count_pos_iff.mpr hz
  have hl : Growing (lhs E) := by intro _ _ h; exact lhs_mono E h
  have hr : Growing (rhs E) := by intro _ _ h; exact rhs_mono E h
  simp only [hard,List.count_append,List.count_reverse,List.count_replicate,leftLayers,
    rightLayers,centerLayer,layers_count hl,layers_count hr,emit_count,ite_eq_right he,
    beq_iff_eq,ite_eq_right (Ne.symm h0)] at hp
  omega

theorem length_bound {E : List Nat} (hs : Slow 0 E) {q : Nat} (hn : period E ≤ q) :
    (hard E q 0).length ≤ keys E * ((80*E.length+2)*q) := by
  have hn' : 2^0 * period E ≤ q := by simpa
  have hl : Growing (lhs E) := by intro _ _ h; exact lhs_mono E h
  have hr : Growing (rhs E) := by intro _ _ h; exact rhs_mono E h
  simp only [hard,List.length_append,List.length_reverse,List.length_replicate,Nat.add_zero,
    leftLayers,rightLayers,centerLayer,layers_length hl,layers_length hr,emit_length]
  rw [← total_add,← total_add,← total_const]
  apply total_le
  intro z _
  have h1 := lhs_bound hs hn' (by simp : 2^0*q ≤ q) z
  have h2 := rhs_bound hs hn' (Nat.le_refl q) z
  have h3 := core_bound hs hn' z
  have hq := Nat.lt_of_lt_of_le (period_pos E) hn
  rw [Nat.mul_left_comm E.length 32] at h1 h2
  rw [Nat.mul_left_comm E.length 16] at h3
  rw [Nat.add_mul,Nat.mul_assoc]
  omega

def rate (p : Nat) := 82*(p+4)^5

theorem rate_pos (p : Nat) : 0 < rate p := Nat.mul_pos (by decide) (Nat.pow_pos (by omega))

theorem layout_bound {q p : Nat} (hq : 2^p ≤ q) :
    (hard (layout p) q 0).length ≤ q * 2^p * rate p := by
  have hu : period (layout p) ≤ q := by rw [period,width_layout]; exact hq
  have hh := short_layout p
  have hl : 80*(layout p).length+2 ≤ 82*(p+4) := by omega
  calc
    _ ≤ _ := length_bound (slow_layout p) hu
    _ ≤ ((p+4)^4*2^p) * ((82*(p+4))*q) :=
        Nat.mul_le_mul (keys_layout p) (Nat.mul_le_mul_right _ hl)
    _ = _ := by rw [rate,Nat.pow_succ (p+4) 4]; grind

theorem realize {q p n : Nat} (hq : 2^p ≤ q) (hn : q*2^p*rate p ≤ n) :
    ∃ A : List Nat, A.length = n ∧ (∀ x ∈ A, x < n) ∧
      Encodes A p q (lo (layout p) q) (hi (layout p) q) (decode (layout p)) := by
  let E := layout p
  let pad := n - (hard E q 0).length
  have he : (hard E q pad).length = n :=
    (hard_size E q pad).trans (Nat.add_sub_of_le (Nat.le_trans (layout_bound hq) hn))
  refine ⟨hard E q pad,he,?_,?_⟩
  · intro z hz
    rw [← he]; exact hard_small E q pad z hz
  · have hh := encoded (layout p) q pad
    rw [width_layout] at hh
    exact hh

def precision (t : Nat) := (t+1).log2+7

theorem period_range (t : Nat) :
    36*t ≤ 2^precision t ∧ 2^precision t ≤ 128*(t+1) := by
  have h : t+1 ≠ 0 := by omega
  have hl := Nat.log2_self_le h
  have hr := (Nat.log2_lt h).mp (Nat.lt_succ_self _)
  rw [Nat.pow_succ] at hr
  rw [precision,Nat.pow_add]
  omega

theorem tradeoff {n S t p : Nat} (h : Works n S t) (ht : 36*t ≤ 2^p) :
    n^2 ≤ 32*(S+n)*(2^p)^2*(rate p)^2 := by
  let d := 2^p
  let m := d*d*rate p
  have pd : 0 < d := Nat.pow_pos (by decide)
  have pm : 0 < m := Nat.mul_pos (Nat.mul_pos pd pd) (rate_pos _)
  have pr := rate_pos p
  by_cases hn : n < m
  · have he : n ≤ d^2*(rate p)^2 := by
      apply Nat.le_trans (Nat.le_of_lt hn)
      rw [Nat.pow_two,Nat.pow_two]; exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ pr)
    calc
      _ = n*n := Nat.pow_two _
      _ ≤ (32*(S+n))*(d^2*(rate p)^2) := Nat.mul_le_mul (by omega) he
      _ = _ := by rw [← Nat.mul_assoc]
  let f := n/m
  let q := f*d
  have hf : 1 ≤ f := (Nat.le_div_iff_mul_le pm).mpr (by simpa using Nat.le_of_not_lt hn)
  have hq : 2^p ≤ q := Nat.le_mul_of_pos_left d hf
  have hfm : f*m = q*d*rate p := by unfold m q; grind
  have hlow : q*2^p*rate p ≤ n := hfm ▸ Nat.div_mul_le_self n m
  obtain ⟨A,ha,hw,hc⟩ := realize hq hlow
  obtain ⟨seeds,draw,hcov⟩ := h A ha hw
  have he : q^2 ≤ 8*S := hc.lower hcov (f := f) rfl ht
  have hhigh : n ≤ 2 * (q*d*rate p) := by
    have hr := Nat.mod_lt n pm
    have hx : m*f + n%m = n := Nat.div_add_mod _ _
    have hy := Nat.le_mul_of_pos_left m hf
    rw [Nat.mul_comm m] at hx
    rw [← hfm]
    omega
  calc
    _ ≤ (2*(q*d*rate p))^2 := Nat.pow_le_pow_left hhigh _
    _ = 4*q^2*d^2*(rate p)^2 := by grind
    _ ≤ 4*(8*S)*d^2*(rate p)^2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ he))
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))

/-- A quantitative barrier for data-dependent endpoint menus and
rectangle candidates. Pointwise success can be 2/3 with expected
budgets under finite coins. -/
theorem geometric_barrier {n S t : Nat} (h : Works n S t) :
    n^2 ≤ 2^32*(S+n)*(t+1)^2*((t+1).log2+11)^10 := by
  obtain ⟨hl,hu⟩ := period_range t
  apply Nat.le_trans (tradeoff h hl)
  have hw : rate (precision t) = 82*((t+1).log2+11)^5 := by
    unfold rate precision; rfl
  rw [hw]
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu 2)))
  have he : 32*128^2*82^2 ≤ 2^32 := by decide
  rw [Nat.mul_pow 128,Nat.mul_pow 82,← Nat.pow_mul]
  calc
    _ = (32*128^2*82^2)*(S+n)*(t+1)^2*((t+1).log2+11)^10 := by grind
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ he))

end RangeMode.Patch
