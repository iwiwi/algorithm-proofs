module

public import Coord.Supply

/-! # Aggregating the tilt, the pins and the exceptional charges -/
@[expose] public section
namespace Coordinated
open ButterflyBarrierLB SplitPriceProb SplitPriceCoupling SplinePotential Cells SplitPricePinning

variable {S : Nat}

def mint (m : Stock S) (i : Fin S) (cut : Bool) : Bank S := fun τ =>
  ε + 5000*(m.cost τ + τ i) + 3000*indBool cut

theorem mint_nn (m : Stock S) (i : Fin S) (cut : Bool) {τ : Tax S} (hn : ∀ i, 0 ≤ τ i) :
    0 ≤ mint m i cut τ := by
  have := m.cost_nn hn; have := hn i; have := (ib_range cut).1
  unfold mint ε; grind

theorem count_limit {n : Nat} (F : Fin n → Rat) (hn : ∀ i, 0 ≤ F i)
    (l : List (Fin n)) {m : Nat} (h : ∀ i, l.count i ≤ m) :
    sumListRat F l ≤ (m:Rat)*sumFinRat F := by
  rw [rsum_count,←sumFinRat_mul_left]
  exact sumFinRat_mono _ _ (fun i =>
    Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (h i)) (hn i))

theorem count_injection {m n : Nat} (f : Fin n → Fin m) (h : ∀ ⦃i j⦄, f i=f j → i=j)
    (i : Fin m) : ((List.finRange n).map f).count i ≤ 1 := by
  apply List.nodup_iff_count.mp
  exact List.pairwise_map.mpr ((List.nodup_finRange n).imp (fun he hh => he (h hh)))

namespace Supply

variable {R : Nat}

def allowance (f : Paint R) (d : Change (10*R)) (i : Fin R) : Rat :=
  mint (store i) (coord 0 (f i)) false d.tax

def used (f : Paint R) (d : Change (10*R)) (k : Nat) : Rat :=
  sumFinRat fun i => if i.val < k then allowance f d i else 0

def spent (f : Paint R) (d : Change (10*R)) (k : Nat) (e : Edges R) : Rat :=
  used f d k + 3000*(Pieces.cuts f e : Rat)

theorem used_step (f : Paint R) (d : Change (10*R)) (i : Fin R) :
    used f d (i.val+1) = used f d i.val + allowance f d i := by
  have he : ∀ j : Fin R, (if j.val < i.val+1 then allowance f d j else 0) =
      (if j.val < i.val then allowance f d j else 0) +
        (if j=i then 1 else 0)*allowance f d j := by
    intro j; by_cases h : j=i
    · subst j; simp; grind
    · have h' : j.val < i.val+1 ↔ j.val < i.val := by omega
      simp [h,h',Rat.add_zero]
  unfold used; rw [sumFinRat_congr _ _ he,sumFinRat_add,sum_indicator]

theorem used_bound (f : Paint R) (d : Change (10*R)) (k : Nat) :
    used f d k ≤ sumFinRat (allowance f d) := by
  apply sumFinRat_mono; intro i
  split
  · exact Rat.le_refl
  · exact mint_nn _ _ _ d.tax_nn

def rows (d : Change (10*R)) (r : Fin 10) (i : Fin R) : Rat := d.tax (coord r i)

theorem row_bound (d : Change (10*R)) (r : Fin 10) :
    sumFinRat (rows d r) ≤ 50000*((R:Rat)*d.t+(countPins d.pins:Rat)) := by
  have hp := count_limit (fun i => indBool (d.pins i)) (fun _ => (ib_range _).1) _
    (count_injection (coord r) (fun _ _ he => inj r he))
  rw [rsum_map] at hp
  change sumListRat _ _ ≤ (_:Rat)*_ at hp
  have hc : (countPins d.pins:Rat) = sumFinRat (fun i => indBool (d.pins i)) :=
    countOnes_eq_sumFinRat d.pins
  rw [←hc] at hp
  change sumFinRat (fun i : Fin R => indBool (d.pins (coord r i))) ≤ _ at hp
  unfold rows Change.tax Change.weight
  rw [sumFinRat_mul_left,sumFinRat_add,sumFinRat_const]
  grind

theorem kit_bound (d : Change (10*R)) :
    sumFinRat (fun i => (store i).cost d.tax) ≤
      9*50000*((R:Rat)*d.t+(countPins d.pins:Rat)) := by
  have he : ∀ i : Fin R, (store i).cost d.tax =
      rows d 9 i + (rows d 1 i+rows d 2 i+rows d 3 i+rows d 4 i) +
        (rows d 5 i+rows d 6 i+rows d 7 i+rows d 8 i) := fun _ => rfl
  rw [sumFinRat_congr _ _ he]
  simp only [sumFinRat_add]
  have := row_bound d 1; have := row_bound d 2; have := row_bound d 3
  have := row_bound d 4; have := row_bound d 5; have := row_bound d 6
  have := row_bound d 7; have := row_bound d 8; have := row_bound d 9
  grind

theorem base_bound (f : Paint R) (d : Change (10*R)) (hm : ∀ i, Pieces.mass f i ≤ Pieces.cap) :
    sumFinRat (fun i => d.tax (coord 0 (f i))) ≤
      50000*((R:Rat)*d.t+100000000000*(countPins d.pins:Rat)) := by
  let F : Fin R → Rat := fun i => indBool (d.pins (coord 0 i))
  have hp := count_limit F (fun _ => (ib_range _).1) _ hm
  rw [rsum_map] at hp
  have h1 : sumFinRat F ≤ ((1:Nat):Rat)*sumFinRat (fun i => indBool (d.pins i)) := by
    have h := count_limit (fun i => indBool (d.pins i)) (fun _ => (ib_range _).1) _
      (count_injection (coord 0) (fun _ _ he => inj 0 he))
    rw [rsum_map] at h; exact h
  have hc : (countPins d.pins:Rat) = sumFinRat (fun i => indBool (d.pins i)) :=
    countOnes_eq_sumFinRat d.pins
  rw [←hc] at h1
  change sumFinRat (fun i => F (f i)) ≤ _ at hp
  unfold Change.tax Change.weight
  rw [sumFinRat_mul_left,sumFinRat_add,sumFinRat_const]
  unfold Pieces.cap F at hp; unfold F at h1; grind

abbrev Link (R : Nat) := Option (Fin R × Fin R)

def add (e : Edges R) : Link R → Edges R
  | none => e
  | some uv => uv::e

def gap (f : Paint R) : Link R → Bool
  | none => false
  | some (u,v) => f u != f v

theorem spent_zero (f : Paint R) (d : Change (10*R)) : spent f d 0 [] = 0 := by
  simp [spent,used,Pieces.cuts,sumFinRat_const]; grind

theorem spent_step (f : Paint R) (d : Change (10*R)) (i : Fin R) (e : Edges R) (a : Link R) :
    spent f d (i.val+1) (add e a) = spent f d i.val e +
      mint (store i) (coord 0 (f i)) (gap f a) d.tax := by
  unfold spent; rw [used_step]
  cases a with
  | none => simp only [add,gap,allowance,mint]; grind
  | some uv =>
    obtain ⟨u,v⟩ := uv
    by_cases h : f u = f v <;>
      simp [add,gap,Pieces.cuts,h,allowance,mint,indBool,Rat.natCast_add] <;> grind

theorem spent_bound (f : Paint R) (d : Change (10*R)) (k : Nat) (e : Edges R)
    (hm : ∀ i, Pieces.mass f i ≤ Pieces.cap) (hc : Pieces.cuts f e * Pieces.cap ≤ 4*R)
    {n : Nat} (hr : R ≤ 17*n) :
    spent f d k e ≤ (1/50000)*(n:Rat)+100000000000000*n*d.t+
        1000000000000000000000000*(countPins d.pins:Rat) := by
  have h1 := used_bound f d k
  have he : ∀ i : Fin R, allowance f d i = ε + 5000*((store i).cost d.tax + d.tax (coord 0 (f i))) := by
    intro i; simp only [allowance,mint,ib_zero]; grind
  rw [sumFinRat_congr _ _ he,sumFinRat_add,sumFinRat_mul_left,sumFinRat_add,sumFinRat_const] at h1
  have h2 := kit_bound d
  have h3 := base_bound f d hm
  have h4 := Rat.natCast_le_natCast.mpr hc
  rw [Rat.natCast_mul,Rat.natCast_mul] at h4
  have h5 := Rat.natCast_le_natCast.mpr hr
  rw [Rat.natCast_mul] at h5
  have h6 := Rat.mul_le_mul_of_nonneg_right h5 d.nonneg
  have h7 : 0 ≤ (countPins d.pins:Rat) := Rat.natCast_le_natCast.mpr (Nat.zero_le _)
  have h8 : 0 ≤ (R:Rat) := Rat.natCast_le_natCast.mpr (Nat.zero_le _)
  have h9 := Rat.mul_nonneg h8 d.nonneg
  unfold spent; unfold ε at h1; unfold Pieces.cap at h4; grind

end Supply
end Coordinated
