module

public import Coord.Cells

/-! # Linear interpolation on consecutive unit intervals -/
@[expose] public section
namespace Cells
open SplinePotential
theorem cast_one : ((1 : Nat) : Rat) = 1 := rfl

def slice (m i : Nat) (x : Rat) : Prop := i < m ∧ (i : Rat) ≤ x ∧ x ≤ (i : Rat) + 1

def pick (m : Nat) (x : Rat) : Nat := min (m-1) x.floor.toNat

theorem pick_spec {m : Nat} {x : Rat} (hm : 0 < m) (hx : 0 ≤ x) (hx' : x ≤ (m : Rat)) :
    slice m (pick m x) x := by
  have h1 := Rat.floor_le x
  have h2 := Rat.lt_floor_add_one x
  rw [Rat.intCast_add] at h2
  have hp : 0 ≤ x.floor := by
    by_cases h : x.floor < 0
    · have hi : ((x.floor : Int) : Rat) ≤ (-1 : Int) := Rat.intCast_le_intCast.mpr (by omega)
      simp at hi h2; grind
    · omega
  have hN : (x.floor.toNat : Rat) = (x.floor : Rat) := by
    rw [← Rat.intCast_natCast, Int.toNat_of_nonneg hp]
  have h3 : ((m-1 : Nat) : Rat) + 1 = (m : Rat) := by
    rw [← cast_one, ← Rat.natCast_add, Nat.sub_add_cancel hm]
  unfold slice pick
  rcases Nat.le_total (m-1) x.floor.toNat with h | h
  · rw [Nat.min_eq_left h]
    have := Rat.natCast_le_natCast.mpr h
    exact ⟨by omega, by grind, by grind⟩
  · rw [Nat.min_eq_right h]
    exact ⟨by omega, by grind, by grind⟩

def line (f : Nat → Rat) (i : Nat) (x : Rat) : Rat := mix (x-i) (f i) (f (i+1))

def linear (f : Nat → Rat) (m : Nat) (x : Rat) : Rat := line f (pick m x) x

theorem line_left (f : Nat → Rat) (i : Nat) : line f i i = f i := by unfold line mix; grind

theorem line_right (f : Nat → Rat) (i : Nat) : line f i (i+1) = f (i+1) := by unfold line mix; grind

theorem slice.lower {m i : Nat} {x : Rat} (h : slice m i x) : 0 ≤ x :=
  Rat.le_trans (Rat.natCast_le_natCast.mpr (Nat.zero_le i)) h.2.1

theorem slice.upper {m i : Nat} {x : Rat} (h : slice m i x) : x ≤ (m : Rat) := by
  have hu := Rat.natCast_le_natCast.mpr (show i+1 ≤ m from h.1)
  rw [Rat.natCast_add, cast_one] at hu
  exact Rat.le_trans h.2.2 hu

theorem slice.does {m i : Nat} {x : Rat} (h : slice m i x) (f : Nat → Rat) :
    linear f m x = line f i x := by
  have hp := pick_spec (Nat.lt_of_le_of_lt (Nat.zero_le _) h.1) h.lower h.upper
  unfold linear; generalize pick m x = j at hp ⊢
  rcases Nat.lt_trichotomy i j with hij | hij | hij
  · have hij' := Rat.natCast_le_natCast.mpr (show i+1 ≤ j from hij)
    rw [Rat.natCast_add, cast_one] at hij'
    have e : ((i : Rat) + 1) = (j : Rat) := by grind [slice]
    have ne : i+1 = j := Rat.natCast_inj.mp (by rw [Rat.natCast_add, cast_one, e])
    rw [show x = (j : Rat) by grind [slice], line_left, ← e, line_right, ne]
  · rw [hij]
  · have hij' := Rat.natCast_le_natCast.mpr (show j+1 ≤ i from hij)
    rw [Rat.natCast_add, cast_one] at hij'
    have e : ((j : Rat) + 1) = (i : Rat) := by grind [slice]
    have ne : j+1 = i := Rat.natCast_inj.mp (by rw [Rat.natCast_add, cast_one, e])
    rw [show x = (i : Rat) by grind [slice], line_left, ← e, line_right, ne]

theorem slice.mix_closed {m i : Nat} {x y t : Rat}
    (hx : slice m i x) (hy : slice m i y) (ht : unit t) : slice m i (mix t x y) := by
  have h1 := mix_mono ht hx.2.1 hy.2.1
  have h2 := mix_mono ht hx.2.2 hy.2.2
  rw [mix_same] at h1 h2
  exact ⟨hx.1,h1,h2⟩

theorem linear_affine {m i : Nat} {x y t : Rat}
    (hx : slice m i x) (hy : slice m i y) (ht : unit t) (f : Nat → Rat) :
    linear f m (mix t x y) = mix t (linear f m x) (linear f m y) := by
  rw [(hx.mix_closed hy ht).does, hx.does, hy.does]
  unfold line mix; grind

theorem slice.scaled {m i : Nat} {x : Rat} (h : slice m i x) : unit (x - i) := by
  obtain ⟨_,ha,hb⟩ := h
  exact ⟨by grind,by grind⟩

theorem line_bounds {f : Nat → Rat} {m i : Nat} (hf : ∀ j, j ≤ m → 0 ≤ f j ∧ f j ≤ 5)
    {x : Rat} (hx : slice m i x) : 0 ≤ line f i x ∧ line f i x ≤ 5 := by
  have ha := hf i (Nat.le_of_lt hx.1)
  have hb := hf (i+1) hx.1
  have hl := mix_mono hx.scaled ha.1 hb.1
  have hr := mix_mono hx.scaled ha.2 hb.2
  rw [mix_same] at hl hr
  exact ⟨hl,hr⟩

private theorem line_part {f : Nat → Rat} {m i : Nat} (hf : ∀ j, j ≤ m → 0 ≤ f j ∧ f j ≤ 5)
    {x y : Rat} (hx : slice m i x) (_hy : slice m i y) (hxy : x ≤ y) :
    line f i x - line f i y ≤ 5*(y-x) ∧ line f i y - line f i x ≤ 5*(y-x) := by
  have ha := hf i (Nat.le_of_lt hx.1)
  have hb := hf (i+1) hx.1
  have hl := rat_mul_nonneg (show 0 ≤ y-x by grind) (show 0 ≤ 5+f i - f (i+1) by grind)
  have hr := rat_mul_nonneg (show 0 ≤ y-x by grind) (show 0 ≤ 5+f (i+1) - f i by grind)
  unfold line mix
  exact ⟨by grind,by grind⟩

theorem linear_lip {f : Nat → Rat} {m : Nat} (hf : ∀ j, j ≤ m → 0 ≤ f j ∧ f j ≤ 5)
    (hm : 0 < m) {x y : Rat} (hx : 0 ≤ x) (hx' : x ≤ (m : Rat))
    (hy : 0 ≤ y) (hy' : y ≤ (m : Rat)) :
    (linear f m x - linear f m y).abs ≤ 5*(x-y).abs := by
  suffices ∀ x y : Rat, 0 ≤ x → x ≤ (m : Rat) → 0 ≤ y → y ≤ (m : Rat) → x ≤ y →
      linear f m x - linear f m y ≤ 5*(y-x) ∧ linear f m y - linear f m x ≤ 5*(y-x) by
    by_cases h : x ≤ y
    · have := this x y hx hx' hy hy' h; unfold Rat.abs; grind
    · have := this y x hy hy' hx hx' (by grind); unfold Rat.abs; grind
  intro x y ha hb hc hd hxy
  have hi := pick_spec hm ha hb
  have hj := pick_spec hm hc hd
  unfold linear; generalize pick m x = i at hi ⊢; generalize pick m y = j at hj ⊢
  by_cases hle : y ≤ (i : Rat)+1
  · have hiy : slice m i y := ⟨hi.1,Rat.le_trans hi.2.1 hxy,hle⟩
    rw [← hj.does f, hiy.does]
    exact line_part hf hi hiy hxy
  by_cases hfar : i+2 ≤ j
  · have := Rat.natCast_le_natCast.mpr hfar
    rw [Rat.natCast_add] at this
    have h1 := line_bounds hf hi
    have h2 := line_bounds hf hj
    exact ⟨by grind [slice],by grind [slice]⟩
  have he : i+1 = j := by
    have hilt : i < j := Rat.natCast_lt_natCast.mp (by grind [slice])
    omega
  have e : (i : Rat)+1 = (j : Rat) := by rw [← he, Rat.natCast_add, cast_one]
  have hi' : slice m i ((i : Rat)+1) := ⟨hi.1,by grind,Rat.le_refl⟩
  have hj' : slice m j (j : Rat) := ⟨hj.1,Rat.le_refl,by grind⟩
  have h1 := line_part hf hi hi' hi.2.2
  have h2 := line_part hf hj' hj hj.2.1
  rw [line_right,he] at h1
  rw [line_left] at h2
  exact ⟨by grind,by grind⟩

end Cells
