module
public import Two.Frontier.Mirrors

@[expose] public section
namespace Two
open Keys Machine Cell

def inversion (P : Int) (s : Keys) (f : Int → Int) (y : Int) :=
  (-pre P s f y) % P

def inverted (P : Int) (s : Keys) (f : Int → Int) (t : Keys) :=
  (t.image (inversion P s f)).entries (fun x => num (flipLine f x))

def joined (s d : Keys) := d.diff (d.diff s)

@[simp] theorem mem_joined (s d : Keys) (x : Int) : x ∈ joined s d ↔ x ∈ s ∧ x ∈ d := by
  simp [joined]
  grind

variable {P y z : Int} {s t d : Keys} {f g : Int → Int}

theorem forward_pre (hp : 0<P) (n : Inside P s) (c : Circle P f)
    (m : y ∈ transmit P f s) : f (pre P s f y) = y := by
  have h := transmit_inside hp f s _ m
  exact (pre_spec hp n c (show repeats P (transmit P f s) y from by
    unfold repeats; rwa [Int.emod_eq_of_lt h.1 h.2])).2

theorem inversion_value (hp : 0<P) (n : Inside P s) (c : Circle P f)
    (m : y ∈ transmit P f s) :
    flipLine f (inversion P s f y) = inversion P s f y + pre P s f y - y := by
  have u : inversion P s f y % P = (-pre P s f y)%P := Int.emod_emod ..
  have h := c.flip.same u
  have e : flipLine f (-pre P s f y) = -y := by
    unfold flipLine
    rw [Int.neg_neg,forward_pre hp n c m]
  omega

theorem inversion_mod (hp : 0<P) (n : Inside P s) (c : Circle P f)
    (m : y ∈ transmit P f s) : (-flipLine f (inversion P s f y))%P = y := by
  have h := transmit_inside hp f s _ m
  have d := div_diff.mpr (Int.emod_emod (-pre P s f y) P)
  rw [inversion_value hp n c m]
  unfold inversion
  rw [show -((-pre P s f y)%P + pre P s f y-y)=y + -((-pre P s f y)%P- -pre P s f y)
    by omega,shift_mod _ (Int.dvd_neg.mpr d),Int.emod_eq_of_lt h.1 h.2]

theorem inverted_at (hp : 0<P) (n : Inside P s) (c : Circle P f)
    (m : y ∈ transmit P f s) :
    inverted P s f (transmit P f s) (inversion P s f y) =
      pair (num (inversion P s f y + pre P s f y - y)) nil := by
  have k : inversion P s f y ∈ (transmit P f s).image (inversion P s f) :=
    (mem_image ..).mpr ⟨_,m,rfl⟩
  rw [inverted,entries,ite_eq_left k,inversion_value hp n c m]

theorem inverted_off (hp : 0<P) (n : Inside P s) (c : Circle P f)
    (m : y ∈ joined (transmit P f s) d) :
    inverted P s f ((transmit P f s).diff d) (inversion P s f y) = nil := by
  have h := (mem_joined ..).mp m
  apply ite_eq_right
  intro u
  obtain ⟨x,a,e⟩ := (mem_image ..).mp u
  obtain ⟨w,k⟩ := (mem_diff ..).mp a
  have l := inversion_mod hp n c w
  rw [e,inversion_mod hp n c h.1] at l
  exact k (l ▸ h.2)

theorem inverted_outside (P : Int) (s d : Keys) (f : Int → Int) (x : Int)
    (u : x ∉ (joined (transmit P f s) d).image (inversion P s f)) :
    inverted P s f (transmit P f s) x =
      inverted P s f ((transmit P f s).diff d) x := by
  have e : x ∈ (transmit P f s).image (inversion P s f) ↔
      x ∈ ((transmit P f s).diff d).image (inversion P s f) := by
    simp only [mem_image,mem_diff,mem_joined] at *
    grind
  simp only [inverted,entries,e]

/-- Removing all dirty pairs leaves the same partial bijection in
the old and new samples. Reinsertion in the second pass is safe. -/
theorem inverted_same (hp : 0<P) (ns : Inside P s) (nt : Inside P t)
    (cf : Circle P f) (cg : Circle P g)
    (out : ∀ y, y ∉ d → (transmit P f s).entries (fun z => num (pre P s f z)) y =
       (transmit P g t).entries (fun z => num (pre P t g z)) y) :
    inverted P s f ((transmit P f s).diff d) =
      inverted P t g ((transmit P g t).diff d) := by
  have e : (transmit P f s).diff d = (transmit P g t).diff d := by
    ext y
    by_cases m : y ∈ d
    · simp [m]
    have u := out y m
    simp only [entries] at u
    simp only [mem_diff]
    split at u <;> split at u <;> simp_all
  have h (y : Int) (m : y ∈ (transmit P f s).diff d) :
      pre P s f y = pre P t g y := by
    have w := (mem_diff ..).mp m
    have a := out y w.2
    simp only [entries,w.1,ite_true,((mem_diff ..).mp (e ▸ m)).1] at a
    simpa using a
  have i (y : Int) (m : y ∈ (transmit P f s).diff d) :
      inversion P s f y = inversion P t g y := by rw [inversion,inversion,h y m]
  have a : ((transmit P f s).diff d).image (inversion P s f) =
      ((transmit P g t).diff d).image (inversion P t g) := by
    ext x
    rw [←e,mem_image,mem_image]
    exact exists_congr (fun y => and_congr_right (fun m => by rw [i y m]))
  funext x
  rw [inverted,inverted,←a,entries,entries]
  split
  next w =>
    obtain ⟨y,m,rfl⟩ := (mem_image ..).mp w
    have z := ((mem_diff ..).mp m).1
    have u : y ∈ transmit P g t := ((mem_diff ..).mp (e ▸ m)).1
    rw [inversion_value hp ns cf z,h y m,i y m,inversion_value hp nt cg u]
  rfl

end Two
