module

public import Diameter.Levels

@[expose] public section

/-!
# Paying for repeated boundary edges

The allowance for a region decreases with its depth and its target
size. A split raises the underlying mass by at most a 1024/L fraction.
-/

namespace Diameter.Carve

open Planar.QCircuit Planar.QPiece

variable {X Y : Type} {G : Layout X Y} {k r L d s : Nat} {u v w : Patch G}

noncomputable def mass (r L : Nat) (u : Patch G) := L*u.p.h + Layout.side r*u.p.marks

noncomputable def credit (r L d : Nat) (u : Patch G) := (L-1024*d)*mass r L u

theorem bonus_size (a : Scale r L) (large : r < u.p.h) :
    (L+Layout.side r)*(2*u.p.jump) ≤ 1024*u.p.h := by
  have h := side_mono (Nat.le_of_lt large)
  have := a.fits
  have := jump_cost u
  have q := (Layout.side_bounds u.p.h).2.2
  rw [Nat.max_eq_right (positive u)] at q
  have p := Nat.mul_le_mul (show L+Layout.side r ≤ 2*Layout.side u.p.h by omega)
    (show 2*u.p.jump ≤ 86*Layout.side u.p.h by omega)
  rw [Nat.mul_mul_mul_comm] at p
  omega

theorem bonus_marks (a : Scale r L) (small : u.p.h ≤ r)
    (big : L*Layout.side r < u.p.marks) :
    L*((L+Layout.side r)*(2*u.p.jump)) ≤ 1024*(Layout.side r*u.p.marks) := by
  have h := side_mono small
  have := a.fits
  have := jump_cost u
  have p := Nat.mul_le_mul (show L+Layout.side r ≤ 2*Layout.side r by omega)
    (show 2*u.p.jump ≤ 86*Layout.side r by omega)
  rw [Nat.mul_mul_mul_comm] at p
  have t := Nat.mul_le_mul_left L p
  rw [Nat.mul_left_comm L (2*86),Nat.mul_left_comm L (Layout.side r)] at t
  have := Nat.mul_le_mul_left (Layout.side r) (Nat.le_of_lt big)
  omega

theorem Common.grow (a : Common u v w) (r L : Nat) :
    mass r L v+mass r L w ≤ mass r L u+(L+Layout.side r)*(2*u.p.jump) := by
  have x := Nat.mul_le_mul_left L a.size
  have y := Nat.mul_le_mul_left (Layout.side r) a.marks
  simp only [mass,Nat.mul_add,Nat.add_mul] at x y ⊢
  omega

theorem Turn.bonus (t : Turn r L u (some (v,w))) (a : Scale r L) :
    L*(mass r L v + mass r L w) ≤ (L+1024)*mass r L u := by
  have b : Common u v w ∧ L*((L+Layout.side r)*(2*u.p.jump)) ≤ 1024*mass r L u := by
    cases t with
    | size c large _ _ =>
      have q := Nat.mul_le_mul_left L (bonus_size a large)
      rw [Nat.mul_left_comm L 1024] at q
      exact ⟨c,Nat.le_trans q (Nat.mul_le_mul_left _ (Nat.le_add_right ..))⟩
    | ports c small big _ _ =>
      exact ⟨c,Nat.le_trans (bonus_marks a small big)
        (Nat.mul_le_mul_left _ (Nat.le_add_left ..))⟩
  have h := Nat.mul_le_mul_left L (b.1.grow r L)
  rw [Nat.mul_add L (mass r L u)] at h
  rw [Nat.add_mul (L)]
  have := b.2
  omega

theorem credit_step {x y e : Nat} (enough : e+1024 ≤ L)
    (p : L*y ≤ (L+1024)*x) : (L-(e+1024))*y ≤ (L-e)*x := by
  let m := L-(e+1024)
  have u : m ≤ L := by unfold m; omega
  have v : L-e = m+1024 := by unfold m; omega
  have q := Nat.mul_le_mul_left m p
  rw [Nat.mul_left_comm m L,←Nat.mul_assoc m (L+1024)] at q
  have a : m*(L+1024) ≤ L*(L-e) := by
    have w := Nat.mul_le_mul_right 1024 u
    rw [v,Nat.mul_add m,Nat.mul_add L,Nat.mul_comm m L]
    omega
  have t := Nat.le_trans q (Nat.mul_le_mul_right x a)
  rw [Nat.mul_assoc L] at t
  exact Nat.le_of_mul_le_mul_left t (by omega)

theorem Turn.split_credit (t : Turn r L u (some (v,w))) (a : Scale r L)
    (enough : 1024*(d+1) < L) :
    credit r L (d+1) v + credit r L (d+1) w ≤ credit r L d u := by
  rw [credit,credit,credit,←Nat.mul_add,Nat.mul_succ]
  rw [Nat.mul_succ] at enough
  exact credit_step (Nat.le_of_lt enough) (t.bonus a)

theorem credit_mass (enough : 1024*d < L) : mass r L u ≤ credit r L d u :=
  Nat.le_mul_of_pos_left _ (Nat.sub_pos_of_lt enough)

theorem credit_size (enough : 1024*d < L) : u.p.h ≤ credit r L d u :=
  Nat.le_trans (Nat.le_mul_of_pos_left u.p.h (show 0 < L by omega))
    (Nat.le_trans (Nat.le_add_right ..) (credit_mass enough))

theorem credit_pos (enough : 1024*d < L) : 0 < credit r L d u :=
  Nat.lt_of_lt_of_le (positive u) (credit_size enough)

theorem Turn.large (t : Turn r L u (some (v,w))) (enough : 1024*d < L) :
    r ≤ credit r L d u := by
  cases t with
  | size _ big _ _ => exact Nat.le_trans (Nat.le_of_lt big) (credit_size enough)
  | ports _ _ big _ _ =>
    have b := Nat.le_mul_of_pos_left (Layout.side r) (show 0 < L by omega)
    have p := Nat.mul_le_mul_left (Layout.side r) (Nat.le_trans b (Nat.le_of_lt big))
    exact Nat.le_trans (Layout.side_bounds r).2.1 (Nat.le_trans p
      (Nat.le_trans (Nat.le_add_left ..) (credit_mass enough)))

theorem lower_scale (t : s ≤ r) : credit s L d u ≤ credit r L d u :=
  Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ (side_mono t)) _)

end Diameter.Carve
