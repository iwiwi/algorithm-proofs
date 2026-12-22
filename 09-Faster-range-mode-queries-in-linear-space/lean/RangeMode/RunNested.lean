module

public import RangeMode.RunVolume

@[expose] public section

namespace RangeMode.Run

theorem hit_exists {m : Nat} {xs : List Nat} :
    0 < hits m xs ↔ ∃ x ∈ xs, m ∣ x := by
  induction xs with
  | nil => simp [hits]
  | cons d ds ih =>
    by_cases h : m ∣ d
    · simp [h,hits,Probe.bit]; omega
    · simp [h,hits,Probe.bit,ih]

namespace Interval

def weight (g : Interval) (m : Nat) := g.floorCount m - g.zero
def sub (g h : Interval) := g.len = 0 ∨ h.lo ≤ g.lo ∧ g.hi ≤ h.hi

theorem weight_eq (g : Interval) {m : Nat} (hm : 0 < m) : g.weight m = hits m g.ds := by
  rw [weight,g.score hm,Nat.add_sub_cancel]

theorem witness {g : Interval} {m : Nat} (hm : 0 < m) :
    0 < g.weight m ↔ ∃ x : Int, g.lo ≤ x ∧ x ≤ g.hi ∧ x ≠ 0 ∧ (m : Int) ∣ x := by
  rw [weight_eq _ hm,hit_exists]
  constructor
  · rintro ⟨d,hd,hv⟩
    obtain ⟨x,hx,hu,hz,rfl⟩ := (member _ _ _).mp hd
    exact ⟨x,hx,by unfold hi; omega,hz,Int.dvd_natAbs.mp (Int.ofNat_dvd.mpr hv)⟩
  · rintro ⟨x,hx,hu,hz,hv⟩
    exact ⟨x.natAbs,(member _ _ _).mpr ⟨x,hx,by unfold hi at hu; omega,hz,rfl⟩,
      Int.ofNat_dvd.mp (Int.dvd_natAbs.mpr hv)⟩

theorem inherits {g h : Interval} {m : Nat} (hm : 0 < m) (hs : g.sub h)
    (hc : h.weight m = 0) : g.weight m = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro ha
  obtain ⟨x,hx,hu,hz,hv⟩ := (witness hm).mp ha
  rcases hs with he|⟨hl,hr⟩
  · unfold hi at hu; omega
  · have := (witness (g := h) hm).mpr
      ⟨x,Int.le_trans hl hx,Int.le_trans hu hr,hz,hv⟩
    omega

end Interval

namespace Grid

theorem nested {g f : Grid} {U V R i j a b : Nat} (h : Smooth g U V R)
    (hs : Smooth f U V R) (hx : f.X = g.X) (hy : f.Y = g.Y) (hc : f.C = g.C)
    (ha : g.I.first i ≤ f.I.first a) (ha' : f.I.last a ≤ g.I.last i)
    (hb : g.J.first j ≤ f.J.first b) (hb' : f.J.last b ≤ g.J.last j) :
    (f.interval a b).sub (g.interval i j) := by
  right
  rw [interval_hi h,interval_hi hs]
  have h1 := h.left.monotone _ _ ha
  have h2 := h.left.monotone _ _ ha'
  have h3 := h.right.monotone _ _ hb
  have h4 := h.right.monotone _ _ hb'
  have h5 := (h.down (f.J.first b)).monotone _ _ ha
  have h6 := (h.down (f.J.last b)).monotone _ _ ha'
  have h7 := (h.across (g.I.first i)).monotone _ _ hb
  have h8 := (h.across (g.I.last i)).monotone _ _ hb'
  simp only [interval,low,high,hx,hy,hc] at *; omega

end Grid
end RangeMode.Run
