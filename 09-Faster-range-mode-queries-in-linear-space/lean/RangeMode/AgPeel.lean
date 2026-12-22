module

public import RangeMode.FineCache

@[expose] public section

namespace RangeMode.AG
open Thin Digits Rule Bulk

/-- A uniform input bound includes the unused part of every packet stripe. -/
def Mat (X : Matrix) (F : Nat) := ∀ i j, (X i j).natAbs ≤ F
def VecAll (x : VectorI) (F : Nat) := ∀ i, (x i).natAbs ≤ F

theorem Mat.limit {X : Matrix} {F : Nat} (h : Mat X F) (n d : Nat) :
    RangeMode.Bounded X n d F := fun i _ j _ => h i j

/-- Bound the sum of the absolute contributions of a single tile, using
the private and shared estimates separately. -/
def Amplifies (T : Tile) (s : Nat) :=
  ∀ {F} {X : Matrix}, Mat X F → ∀ u < T.M, (T.f u X).natAbs ≤ s*F

theorem left_scale (m : Nat) : Amplifies (left m) (scale m) := by
  intro F X hx u hu
  change u<count m at hu
  have ha := hx.limit (rowSize m) 2
  simp only [left]
  split
  · rename_i hp
    exact privateL_bound ha (high_ok ((Nat.div_lt_iff_lt_mul (col_pos m)).mpr hp)) (low_ok _ _)
  rename_i hp
  have hb : u-privateCount m < common m := by unfold count at hu; omega
  apply Nat.le_trans (left_bound ha ((Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr hb))
  exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by decide))

theorem right_scale (m : Nat) : Amplifies (right m) (scale m) := by
  intro F X hx u _
  have ha := hx.limit (colSize m) 2
  simp only [right]
  split
  · rename_i hp
    exact privateR_bound ha (high_ok ((Nat.div_lt_iff_lt_mul (col_pos m)).mpr hp))
      (Nat.mod_lt _ (col_pos m))
  apply Nat.le_trans (right_bound ha (Nat.mod_lt _ (Nat.pow_pos (by decide))))
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (by unfold scale; omega)

theorem Amplifies.step {t : Tile} {s F : Nat} {X : Matrix} (ha : Amplifies t s)
    (hx : Mat X F) {u : Nat} (hu : u<t.M) : Mat (t.step u X) (s*F) :=
  fun i z => ha (X:=window X t.R t.D i z) (fun _ _ => hx _ _) u hu

theorem Amplifies.chain {t : Tile} {s F : Nat} {X : Matrix} (ha : Amplifies t s)
    (hx : Mat X F) (h p : Nat) : Mat (t.chain h p X) (s^h*F) := by
  induction h generalizing X p F with
  | zero => simpa [Tile.chain] using hx
  | succ h ih =>
    rw [Tile.chain,Nat.pow_succ,Nat.mul_assoc]
    exact ih (ha.step hx (Nat.mod_lt p t.hm)) _

theorem Amplifies.grouped {t : Tile} {s : Nat} (ha : Amplifies t s) (h : Nat) :
    Amplifies (t.grouped h) (s^h) :=
  by intro F X hx u _; exact ha.chain hx h u 0 0

theorem tree_mag {m r c z t s F : Nat} {X Y : Matrix} (hx : Mat X F) (hy : Mat Y F) :
    SmallMem (materialize m r c z t s X Y) (full m r c t s)
      ((2^t*z) * ((scale m)^t * F)^2) := by
  induction t generalizing s F X Y with
  | zero =>
    cases s with
    | zero =>
      rw [materialize,full,Nat.pow_zero (scale m),Nat.one_mul,Nat.one_mul,Nat.pow_two]
      apply pack_small
      intro i hi j hj
      exact entry_bound (hx.limit _ _) (hy.limit _ _) hi hj
    | succ s => simp [SmallMem,full]
  | succ t ih =>
    cases s with
    | zero =>
      rw [materialize,full,Nat.pow_two]
      apply pack_small
      intro i hi j hj
      exact Nat.le_trans (entry_bound (hx.limit _ _) (hy.limit _ _) hi hj)
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul
          (Nat.le_mul_of_pos_left _ (Nat.pow_pos (scale_pos m)))
          (Nat.le_mul_of_pos_left _ (Nat.pow_pos (scale_pos m)))))
    | succ s =>
      rw [materialize,full,Nat.pow_succ (scale m),Nat.mul_assoc ((scale m)^t)]
      have h : 2^t*z ≤ 2^(t+1)*z :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
      apply append_small
      · apply pack_small
        intro u hu
        have hp : u<count m := Nat.lt_of_lt_of_le hu (Nat.le_add_right _ _)
        have ha := Amplifies.step (left_scale m) hx hp
        have hb := Amplifies.step (right_scale m) hy hp
        rw [left_private hu] at ha
        rw [right_private hu] at hb
        exact fun _ hi => Nat.le_trans (ih ha hb _ hi) (Nat.mul_le_mul_right _ h)
      apply pack_small
      intro u hu
      have hp : privateCount m+u<count m := Nat.add_lt_add_left hu _
      have ha := Amplifies.step (left_scale m) hx hp
      have hb := Amplifies.step (right_scale m) hy hp
      rw [left_shared] at ha
      rw [right_shared] at hb
      exact fun _ hi => Nat.le_trans (ih ha hb _ hi) (Nat.mul_le_mul_right _ h)

end RangeMode.AG
