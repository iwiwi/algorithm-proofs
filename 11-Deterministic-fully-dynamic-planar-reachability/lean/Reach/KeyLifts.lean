module
public import Reach.CollectRepair

@[expose] public section

/-! Change the ambient edge type of a sphere. Only the image of
the list is used. There need not be any ambient rotation. -/
namespace Reach.Pairs
open Flux
variable {X Y E J : Type} {p : Ends X J} {P : Ends X E} {q : Ends Y J} {Q : Ends Y E}
    {k : J → E} {L : List J} {U : List X} {W : List Y}

def lifts (p : Ends X J) (P : Ends X E) (k : J → E) := ∀ i, P (k i) = p i

theorem set_keys (u : Universe U) (p : Ends X J) (h : Inject k) :
    ∃ P, lifts p P k := by
  classical
  obtain ⟨x,_⟩ := u.root
  refine ⟨fun e => if z : ∃ j, k j = e then p z.choose else (x,x),?_⟩
  intro i
  have z : ∃ j, k j = k i := ⟨i,rfl⟩
  exact (dite_eq_left z).trans (congrArg _ (h z.choose_spec))

theorem lifts.join (h : lifts p P k) {x y e} (b : joins p e x y) : joins P (k e) x y := by
  rw [joins,h]; exact b

theorem lifts.full (h : lifts p P k) (f : Full p L) : Full P (L.map k) := by
  intro x y
  apply (f x y).expand
  rintro _ _ ⟨e,v,g⟩
  exact .edge ⟨_,List.mem_map.mpr ⟨_,v,rfl⟩,h.join g⟩

theorem lifts.walk (h : lifts p P k) {x y} (w : Walk p x y L) : Walk P x y (L.map k) := by
  induction w with
  | nil => exact .nil _
  | step j _ ih => exact .step (h.join j) ih

variable [DecidableEq X]
theorem lifts.incident (h : lifts p P k) (x : X) :
    star P x (L.map k) = (star p x L).map k := by
  induction L with
  | nil => rfl
  | cons j v ih =>
    by_cases r : (p j).1 = x <;> by_cases l : (p j).2 = x <;> simp [star,h j,ih,r,l]

theorem lifts.cubic (h : lifts p P k) (b : Cubic p L) : Cubic P (L.map k) := by
  intro x; rw [h.incident,List.length_map]; exact b x

theorem lifts.rot (h : lifts p P k) (z : lifts q Q k)
    (r : Rotation p q L) : Rotation P Q (L.map k) := by
  intro x
  obtain ⟨a,v,m,g⟩ := r x
  rw [h.incident]
  exact ⟨_,_,z.walk m,g.map _⟩

variable [DecidableEq Y]

theorem lifts.sphere (h : lifts p P k) (z : lifts q Q k) (i : Inject k)
    (r : Sphere p q L U W) : Sphere P Q (L.map k) U W :=
  ⟨r.vertices,r.faces,map_once i r.labels,h.full r.connected,z.full r.dualConnected,
    h.rot z r.around,z.rot h r.boundaries,by rw [List.length_map,r.euler]⟩

end Reach.Pairs
