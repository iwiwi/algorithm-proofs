module

public import RangeMode.Cube

@[expose] public section

namespace RangeMode.Mix
open Probe

def interactions (ps : Parts) (q : Nat) (D : Data) := total q (fun i =>
    total q (fun j => bit (link ps i (q+j) D) + bit (link ps (q+j) i D)))

namespace Algorithm
variable {ps : Parts} {M : Nat} (A : Algorithm ps M) {J : Job} {i j t : Nat}

theorem clean_count (hm : 0 < M) (hi : i < J.q) (hj : j < J.q)
    (hc : A.ExactOn J t) (D : Data) :
    total (2^J.m) (fun x => bit (clean ps i (J.q+j) (J.diagonal D i j x)))
        ≤ capacity M t J.m :=
  injective_count (key := A.key J t i j D) (fun _ _ => A.key_bound hm _ _ _ _ _ _)
    (fun _ hx _ hy hx' hy' he => A.diagonal_unique hi hj hc hx hy hx' hy' he)

theorem fixed_pair (hm : 0 < M) (hi : i < J.q) (hj : j < J.q)
    (hc : A.ExactOn J t) (D : Data) :
    2^J.m ≤ capacity M t J.m +
      total (2^J.m) (fun x => bit (link ps i (J.q+j) (edit D i x))) +
      total (2^J.m) (fun y => bit (link ps (J.q+j) i (edit D (J.q+j) y))) := by
  have hh := A.clean_count hm hi hj hc D
  have hv := sum_other J.m (fun y => bit (link ps (J.q+j) i (edit D (J.q+j) y)))
  apply Nat.le_trans _ (Nat.add_le_add (Nat.add_le_add_right hh _) hv)
  rw [← total_add,← total_add]
  have he : 2^J.m = total (2^J.m) (fun _ => 1) := by simp [total_const]
  conv => lhs; rw [he]
  apply total_le
  intro x _
  have hL : link ps i (J.q+j) (edit D i x) = link ps i (J.q+j) (J.diagonal D i j x) :=
    link_local (away_edit _ _ _) ps
  have hR : link ps (J.q+j) i (edit D (J.q+j) (other J.m x)) =
      link ps (J.q+j) i (J.diagonal D i j x) := by
    rw [Job.diagonal,plant,edits (show i ≠ J.q+j by omega)]
    exact link_local (away_edit _ _ _) ps
  rw [hL,hR,clean]
  cases link ps i (J.q+j) (J.diagonal D i j x) <;>
    cases link ps (J.q+j) i (J.diagonal D i j x) <;> decide

theorem averaged_pair (hm : 0 < M) (hi : i < J.q) (hj : j < J.q)
    (hc : A.ExactOn J t) :
    (2^J.m)^(2*J.q) * 2^J.m ≤ (2^J.m)^(2*J.q)*capacity M t J.m +
      2^J.m * cube (2^J.m) (2*J.q) (fun D =>
        bit (link ps i (J.q+j) D) + bit (link ps (J.q+j) i D)) := by
  have hh := cube_le (d := 2^J.m) (n := 2*J.q) (A.fixed_pair hm hi hj hc)
  rw [cube_const,cube_add,cube_add,cube_const,
    resample _ (fun D => bit (link ps i (J.q+j) D)) (by omega : i < 2*J.q),
    resample _ (fun D => bit (link ps (J.q+j) i D)) (by omega : J.q+j < 2*J.q)] at hh
  rw [cube_add,Nat.mul_add (2^J.m)]
  omega

theorem mixing_average (hm : 0 < M) (hc : A.ExactOn J t) :
    J.q^2*((2^J.m)^(2*J.q)*2^J.m) ≤ J.q^2*((2^J.m)^(2*J.q)*capacity M t J.m) +
      2^J.m * cube (2^J.m) (2*J.q) (interactions ps J.q) := by
  have hh := total_le (n := J.q) fun i hi =>
    total_le (n := J.q) fun j hj => A.averaged_pair hm hi hj hc
  simp only [total_const,total_add,total_scale] at hh
  unfold interactions
  rw [cube_flip]
  simp only [cube_flip]
  rw [Nat.pow_two,Nat.mul_assoc J.q,Nat.mul_assoc J.q]
  exact hh

/-- Quantitative barrier. B counts *distinct ordered* left/right
interactions across all the preparatory components on any one input.
M bounds the number of possible transcripts per probe, t the probe
cap. No restriction on preparation time. -/
theorem mixing (hm : 0 < M) (hc : A.ExactOn J t) {B : Nat}
    (hb : ∀ D, interactions ps J.q D ≤ B) :
    J.q^2 * 2^J.m ≤ J.q^2 * capacity M t J.m + 2^J.m * B := by
  have he := A.mixing_average hm hc
  have hu := cube_le (d := 2^J.m) (n := 2*J.q) hb
  rw [cube_const] at hu
  have pos : 0 < (2^J.m)^(2*J.q) := Nat.pow_pos (Nat.pow_pos (by decide))
  apply Nat.le_of_mul_le_mul_left _ pos
  calc
    _ = J.q^2*((2^J.m)^(2*J.q)*2^J.m) := by grind
    _ ≤ _ := he
    _ ≤ J.q^2*((2^J.m)^(2*J.q)*capacity M t J.m) + 2^J.m * ((2^J.m)^(2*J.q)*B) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ hu) _
    _ = _ := by grind

theorem dense (hm : 0 < M) (hc : A.ExactOn J t) {B : Nat}
    (hb : ∀ D, interactions ps J.q D ≤ B)
    (short : 2 * capacity M t J.m ≤ 2^J.m) : J.q^2 ≤ 2*B := by
  have hh := A.mixing hm hc hb
  have he := Nat.mul_le_mul_left (J.q^2) short
  rw [Nat.mul_left_comm] at he
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^J.m from Nat.pow_pos (by decide))
  rw [Nat.mul_assoc, Nat.mul_comm B]
  omega

end Algorithm
end RangeMode.Mix
