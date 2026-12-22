module
public import Reach.Subdivide

@[expose] public section

/-! Extend the cyclic permutation to the two new degree-two vertices. -/
namespace Reach.Thirds
open Flux Tape
variable {V F E : Type} {p : Ends V E} {d : Ends F E} {r : Dart E → Dart E}

def outer (x : Dart E) : Dart (Rail E) := (.inl x,false)
def back (x : Dart E) : Dart (Rail E) := (.inl x,true)
def inner (x : Dart E) : Dart (Rail E) := (.inr x.1,x.2)

def rot (r : Dart E → Dart E) : Dart (Rail E) → Dart (Rail E)
  | (.inl x,false) => outer (r x)
  | (.inl x,true) => inner x
  | (.inr e,b) => back (e,b)

theorem slots (z : Dart (Rail E)) : ∃ x, z = outer x ∨ z = back x ∨ z = inner x := by
  rcases z with ⟨x|e,b⟩
  · cases b
    · exact ⟨x,.inl rfl⟩
    · exact ⟨x,.inr (.inl rfl)⟩
  · exact ⟨(e,b),.inr (.inr rfl)⟩

theorem rot_inj (q : Inject r) : Inject (rot r) := by
  intro a b
  obtain ⟨x,h⟩ := slots a
  obtain ⟨y,u⟩ := slots b
  rcases h with rfl|rfl|rfl <;> rcases u with rfl|rfl|rfl <;>
    simp [outer,back,inner,rot]
  · exact fun h => q h
  · exact fun h t => Prod.ext h t

theorem site_inner (p : Ends V E) (x : Dart E) : site (ends p) (inner x) = .inr x := by
  obtain ⟨e,b⟩ := x
  cases b <;> rfl

theorem same_site (o : Orders p d r) (x y : Dart E) (h : site p x = site p y) :
    Path (Step (rot r)) (outer x) (outer y) := by
  have a := o.runs _ _ h
  clear h
  induction a with
  | nil => exact .nil
  | @step _ z _ f ih =>
    unfold Step at f
    subst z
    exact ih.step rfl

theorem orders (o : Orders p d r) : Orders (ends p) (side d) (rot r) := by
  refine ⟨rot_inj o.perm,?_,?_,?_⟩
  · intro a
    obtain ⟨x,h⟩ := slots a
    rcases h with rfl|rfl|rfl
    · exact congrArg Sum.inl (o.tail x)
    · exact site_inner _ _
    · exact (site_inner _ _).symm
  · intro a
    obtain ⟨x,h⟩ := slots a
    rcases h with rfl|rfl|rfl
    · exact o.face x
    · rfl
    · rfl
  intro a b
  obtain ⟨x,h⟩ := slots a
  obtain ⟨y,u⟩ := slots b
  have q (v : Dart E) : site (ends p) (outer v) = .inl (site p v) := rfl
  have s (v : Dart E) : site (ends p) (back v) = .inr v := rfl
  rcases h with rfl|rfl|rfl <;> rcases u with rfl|rfl|rfl <;> simp only [q,s,site_inner,
    Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq,false_implies]
  · exact same_site o x y
  · rintro rfl; exact .nil
  · rintro rfl; exact .edge rfl
  · rintro rfl; exact .edge rfl
  · rintro rfl; exact .nil

end Reach.Thirds
