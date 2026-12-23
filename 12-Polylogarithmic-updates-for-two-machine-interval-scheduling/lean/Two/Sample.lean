module

public import Two.Batch

@[expose] public section

namespace Two

open Keys Machine Cell

variable {P a b w : Int} {s t : Keys} {f g : Int → Int}

/-- A restriction of the periodic copies to at most one turn. -/
def slice (P : Int) (s : Keys) (a b : Int) : Keys :=
  .ofList ((s.list.map (turn P b)).filter (fun z => decide (a ≤ z)))

theorem mem_slice (hp : 0 < P) (n : Inside P s) (len : b-P < a) (x : Int) :
    x ∈ slice P s a b ↔ repeats P s x ∧ a ≤ x ∧ x ≤ b := by
  simp only [slice,mem_of,List.mem_filter,List.mem_map,mem_list,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨z,hz,rfl⟩,le⟩
    have h := n z hz
    exact ⟨by unfold repeats; rw [turn_mod,Int.emod_eq_of_lt h.1 h.2]; exact hz,le,
      (turn_bounds hp _ _).2⟩
  · rintro ⟨m,l,r⟩
    exact ⟨⟨_,m,by
      rw [turn_same b (Int.emod_emod x P),turn_eq (by omega) r]⟩,l⟩

/-- Actual, unwrapped output values on a slice. -/
def outputs (P : Int) (s : Keys) (a b : Int) (f : Int → Int) :=
  (slice P s a b).image f

theorem mem_outputs (hp : 0 < P) (n : Inside P s) (len : b-P < a) (y : Int) :
    y ∈ outputs P s a b f ↔ ∃ x, repeats P s x ∧ a ≤ x ∧ x ≤ b ∧ f x = y := by
  simp only [outputs,mem_image,mem_slice hp n len,and_assoc]

theorem outputs_span (hp : 0 < P) (n : Inside P s) (len : b-P < a) (c : Circle P f) :
    Span (outputs P s a b f) (f a) (max (f a-1) (f b)) := by
  refine ⟨by omega,?_⟩
  intro y h
  obtain ⟨x,_,u,v,rfl⟩ := (mem_outputs hp n len _).mp h
  have l := c.mono u
  have r := c.mono v
  omega

/-- Skip an entire value of the image by searching the domain for the
first occupied input at or above a preimage boundary. -/
theorem outputs_next (hp : 0 < P) (n : Inside P s) (len : b-P < a)
    (c : Circle P f) (z : Int) :
    let x := s.ceil P (max a (lower P f z))
    let r := max (f a - 1) (f b)
    (outputs P s a b f).next z r = if x ≤ b then f x else r+1 := by
  intro x r
  have e : Ceiling P s (max a (lower P f z)) x := ceil_spec hp s _
  have hx := e.bounds
  apply next_iff
  have minHit : ∀ y ∈ outputs P s a b f, z ≤ y → x ≤ b ∧ f x ≤ y := by
    intro y h l
    obtain ⟨u,m,k,j,rfl⟩ := (mem_outputs hp n len _).mp h
    have w := (lower_le hp c _ _).mpr l
    have q := e.le u m (by omega)
    exact ⟨by omega,c.mono q⟩
  split
  next h =>
    have m := e.hit (by omega)
    have l : lower P f z ≤ x := by omega
    have := c.mono h
    exact ⟨.inr ⟨(mem_outputs hp n len _).mpr ⟨x,m,by omega,h,rfl⟩,
      (lower_le hp c _ _).mp l,by unfold r; omega⟩,
      fun y hy lt _ => (minHit y hy lt).2⟩
  next h =>
    exact ⟨.inl rfl,fun y hy lt _ => False.elim (h (minHit y hy lt).1)⟩

/-- A sample stores a lifted first preimage at each attained output residue. -/
def pre (P : Int) (s : Keys) (f : Int → Int) (y : Int) :=
  s.ceil P (lower P f y)

def sample (P : Int) (s : Keys) (f : Int → Int) : Cell :=
  (transmit P f s).table (fun y => num (pre P s f y))

theorem pre_le (hp : 0 < P) (c : Circle P f) {x y : Int} (m : repeats P s x)
    (e : y ≤ f x) : pre P s f y ≤ x :=
  (ceil_spec hp s _).le x m ((lower_le hp c _ _).mpr e)

theorem pre_spec (hp : 0 < P) (n : Inside P s) (c : Circle P f) {y : Int}
    (e : repeats P (transmit P f s) y) :
    repeats P s (pre P s f y) ∧ f (pre P s f y) = y := by
  rw [transmit_eq n c] at e
  obtain ⟨x,m,rfl⟩ := e
  have l := (lower_le hp c x (f x)).mpr (Int.le_refl _)
  have q : x < lower P f (f x) + P := by
    have u := c.shift x (-P) (Int.dvd_neg.mpr (Int.dvd_refl _))
    have := lower_le hp c (x + -P) (f x)
    omega
  have a := pre_le hp c m (Int.le_refl (f x))
  have k : Ceiling P s (lower P f (f x)) (pre P s f (f x)) := ceil_spec hp s _
  exact ⟨k.hit (by omega),Int.le_antisymm (c.mono a)
    ((lower_le hp c _ _).mp k.bounds.1)⟩

theorem pre_shift (hp : 0 < P) (n : Inside P s) (c : Circle P f) {y d : Int}
    (e : repeats P (transmit P f s) y) (hd : P ∣ d) :
    pre P s f (y+d) = pre P s f y + d := by
  have m := pre_spec hp n c e
  have v := pre_spec hp n c (repeats_per _ _ _ e d hd)
  have u : pre P s f (y+d) ≤ pre P s f y + d :=
    pre_le hp c (repeats_per _ _ _ m.1 d hd) (by rw [c.shift _ _ hd, m.2]; omega)
  have dn := Int.dvd_neg.mpr hd
  have z : pre P s f y ≤ pre P s f (y+d) + -d :=
    pre_le hp c (repeats_per _ _ _ v.1 _ dn) (by rw [c.shift _ _ dn,v.2]; omega)
  omega

theorem pre_member (hp : 0 < P) (n : Inside P s) (c : Circle P f) {y : Int}
    (lo : 0 ≤ y) (hi : y < P) :
    y ∈ transmit P f s ↔ repeats P s (pre P s f y) ∧ f (pre P s f y) = y := by
  constructor
  · intro m
    exact pre_spec hp n c (by unfold repeats; rw [Int.emod_eq_of_lt lo hi]; exact m)
  · rintro ⟨m,e⟩
    have g : sent f (repeats P s) y := ⟨_,m,e⟩
    rwa [← transmit_eq n c,repeats,Int.emod_eq_of_lt lo hi] at g

/-- Overlay sampled inverse values on the previous prefix. -/
def overlay (P : Int) (base : Int → Int) (s : Keys) (h : Int → Int) (x : Int) : Int :=
  let z := (transmit P h s).ceil P x
  if z < x+P then min (base x) (pre P s h z) else base x

theorem overlay_eq {base : Int → Int} (hp : 0 < P) (c : Circle P f) (n : Inside P s)
    (above : ∀ x, f x ≤ base x)
    (hit : ∀ x, f x ≠ base x → repeats P s (f x)) :
    overlay P base s (adj P f) = f := by
  funext x
  let t := transmit P (adj P f) s
  let z := t.ceil P x
  let v := pre P s (adj P f) z
  have a := c.adjoint hp
  have k : Ceiling P t x z := ceil_spec hp _ _
  have zx := k.bounds.1
  have u : z < x+P → f x ≤ v := by
    intro lt
    have e : adj P f v = z := (pre_spec hp n a (k.hit lt)).2
    exact (adj_le hp c _ _).mp (by omega)
  have w := above x
  change (if z < x+P then min (base x) v else base x) = _
  by_cases e : f x = base x
  · split
    next le => have := u le; omega
    · omega
  have m := hit x e
  have j : repeats P t (adj P f (f x)) := by
    unfold t
    rw [transmit_eq n a]
    exact ⟨_,m,rfl⟩
  have ge := (adj_le hp c x (f x)).mpr (Int.le_refl _)
  have b := k.le _ j ge
  have hi : adj P f (f x) < x + P := by
    have := adj_le hp c (x+P) (f x)
    rw [c.shift x P (Int.dvd_refl _)] at this
    omega
  have l : v ≤ f x := pre_le hp a m b
  rw [ite_eq_left (by omega)]
  have := u (by omega)
  omega

end Two
