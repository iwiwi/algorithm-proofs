module
public import Two.Frontier.RepairMany

@[expose] public section
namespace Two
open Keys Machine Cell

/-- Mirror a sample by interchanging the two coordinates and negating
both. A predecessor in the other direction is now a ceiling search. -/
def reflects (P : Int) (s : Keys) (f : Int → Int) :=
  transmit P (fun z => -pre P s f z) (transmit P f s)

def flipLine (f : Int → Int) (x : Int) := -f (-x)

def mirror (P : Int) (s : Keys) (f : Int → Int) :=
  (reflects P s f).table (fun z => num (flipLine f z))

def sheet (P : Int) (s : Keys) (f : Int → Int) :=
  pair (sample P s f) (mirror P s f)

variable {P x y b z : Int} {s : Keys} {f : Int → Int}

theorem Circle.flip (c : Circle P f) : Circle P (flipLine f) where
  mono h := Int.neg_le_neg (c.mono (Int.neg_le_neg h))
  shift x d hd := by
    unfold flipLine
    rw [show -(x+d) = -x + -d by omega, c.shift _ _ (Int.dvd_neg.mpr hd)]
    omega

theorem reflect_here (hp : 0<P) (n : Inside P s) (c : Circle P f)
    (m : repeats P (transmit P f s) y) :
    repeats P (reflects P s f) (-pre P s f y) := by
  apply (mem_image ..).mpr
  refine ⟨y%P,m,?_⟩
  have d := div_diff.mpr (Int.emod_emod y P)
  have r := pre_shift hp n c m d
  rw [show y+(y%P-y)=y%P by omega] at r
  dsimp only
  rw [show -pre P s f (y%P) = -pre P s f y + -(y%P-y) by omega,
    shift_mod _ (Int.dvd_neg.mpr d)]

theorem reflect_iff (hp : 0<P) (n : Inside P s) (c : Circle P f) :
    repeats P (reflects P s f) (-x) ↔ repeats P s x ∧ pre P s f (f x) = x := by
  constructor
  · intro m
    obtain ⟨a,u,e⟩ := (mem_image ..).mp m
    have ma : repeats P (transmit P f s) a := by
      have v := transmit_inside hp f s a u
      unfold repeats
      rwa [Int.emod_eq_of_lt v.1 v.2]
    have d : P ∣ x-pre P s f a := by
      rw [show x-pre P s f a = -pre P s f a - -x by omega]
      exact div_diff.mpr e
    obtain ⟨k,r⟩ := pre_spec hp n c ma
    have h : pre P s f a + (x-pre P s f a) = x := by omega
    have l := c.shift (pre P s f a) _ d
    rw [h,r] at l
    rw [l,pre_shift hp n c ma d,h]
    exact ⟨h ▸ repeats_per _ _ _ k _ d,rfl⟩
  · rintro ⟨m,e⟩
    have u : repeats P (transmit P f s) (f x) := by
      rw [transmit_eq n c]
      exact ⟨_,m,rfl⟩
    simpa only [e] using reflect_here hp n c u

/-- Maximum of b and all sampled values f(t) with t ≤ y, on the lift. -/
def floorSample (P : Int) (s : Keys) (f : Int → Int) (y b : Int) :=
  let z := (reflects P s f).ceil P (-y)
  if z < -y+P then max b (f (-z)) else b

theorem floor_base (P : Int) (s : Keys) (f : Int → Int) (y b : Int) :
    b ≤ floorSample P s f y b := by
  unfold floorSample
  dsimp only
  split
  · exact Int.le_max_left ..
  exact Int.le_refl _

theorem floor_left (hp : 0<P) (n : Inside P s) (c : Circle P f)
    (m : repeats P s x) (u : x ≤ y) (b : Int) : f x ≤ floorSample P s f y b := by
  have k : repeats P (transmit P f s) (f x) := by
    rw [transmit_eq n c]
    exact ⟨_,m,rfl⟩
  have w := pre_le hp c m (Int.le_refl (f x))
  have e := (ceil_spec hp (reflects P s f) (-y)).le _ (reflect_here hp n c k) (by omega)
  have l := c.mono (Int.neg_le_neg e)
  rw [Int.neg_neg,(pre_spec hp n c k).2] at l
  have q : (reflects P s f).ceil P (-y) < -y+P := by
    let a := -pre P s f (f x)
    have n₀ := Int.emod_nonneg (a+y) (show P≠0 by omega)
    have n₁ := Int.emod_lt_of_pos (a+y) hp
    let d := (a+y)%P-(a+y)
    have k₁ : P ∣ d := div_diff.mpr (Int.emod_emod ..)
    have m₁ : repeats P (reflects P s f) (a+d) :=
      repeats_per _ _ _ (reflect_here hp n c k) _ k₁
    have := (ceil_spec hp (reflects P s f) (-y)).le _ m₁ (by unfold d; omega)
    unfold d at *
    omega
  rw [floorSample,ite_eq_left q]
  exact Int.le_trans l (Int.le_max_right ..)

theorem floor_right (hp : 0<P) (n : Inside P s) (c : Circle P f)
    (u : b ≤ z) (q : ∀ x, repeats P s x → x ≤ y → f x ≤ z) :
    floorSample P s f y b ≤ z := by
  unfold floorSample
  dsimp only
  split
  next h =>
    have t := ceil_spec hp (reflects P s f) (-y)
    have a := t.hit h
    have := t.bounds
    apply Int.max_le.mpr
    exact ⟨u,q _ ((reflect_iff hp n c).mp (by rw [Int.neg_neg]; exact a)).1 (by omega)⟩
  exact u

end Two
