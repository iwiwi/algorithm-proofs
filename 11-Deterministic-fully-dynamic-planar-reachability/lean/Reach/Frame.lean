module
public import Reach.Converse

@[expose] public section

/-! Split a high-degree rotation into a wheel on its ports. We
discard a loop on a one-dart star and one of the two parallel rim
links on a two-dart star. The choice between these last two has
no effect on adjacency. -/
namespace Reach.Ports
open Flux Tape

structure Frame (V F E : Type) where
  p : Ends V E
  d : Ends F E
  r : Dart E → Dart E
  order : Orders p d r
  prev : Dart E → Dart E
  pred : ∀ x, r (prev x) = x
  rank : Dart E → Nat
  distinct : Inject rank

variable {V F E : Type} {p : Ends V E} {d : Ends F E} {r : Dart E → Dart E}
    {L : List E} {x y : Dart E}

theorem before (o : Orders p d r) (x : Dart E) : ∃ y, r y = x := by
  have k (a) (h : Path (Step r) (r x) a) : ∃ y, r y = a := by
    cases h with
    | nil => exact ⟨_,rfl⟩
    | step _ m => exact ⟨_,m⟩
  exact k _ (o.runs _ _ (o.tail _))

theorem frame [DecidableEq E] (o : Orders p d r) (all : ∀ e, e ∈ L) :
    ∃ f : Frame V F E, f.p = p ∧ f.d = d ∧ f.r = r :=
  ⟨⟨p,d,r,o,fun x => Classical.choose (before o x),fun x => Classical.choose_spec (before o x),
    (allDarts L).idxOf,fun {x y} h =>
      Contours.idx_unique (all_slots all x) (all_slots all y) h⟩,rfl,rfl,rfl⟩

namespace Frame
variable (f : Frame V F E)

def big (v : V) := ∀ x, site f.p x = v → f.r (f.r x) ≠ x
def keep (x : Dart E) := f.r x ≠ x ∧ (f.r (f.r x) ≠ x ∨ f.rank x < f.rank (f.r x))
abbrev Rim := {x : Dart E // f.keep x}
abbrev Edge := E ⊕ f.Rim
abbrev Core := {v : V // f.big v}
abbrev Face := F ⊕ f.Core

theorem next_prev (x : Dart E) : f.prev (f.r x) = x := f.order.perm (f.pred _)

theorem prev_site (x : Dart E) : site f.p (f.prev x) = site f.p x :=
  (f.order.tail (f.prev x)).symm.trans (congrArg _ (f.pred x))

theorem two (g : f.r (f.r x) = x) (s : site f.p y = site f.p x) : y = x ∨ y = f.r x := by
  have t := f.order.runs x y s.symm
  clear s
  induction t with
  | nil => exact .inl rfl
  | @step a b _ z ih =>
    change f.r a = b at z
    subst b
    rcases ih with rfl|rfl
    · exact .inr rfl
    · exact .inl g

theorem big_at (x : Dart E) : f.big (site f.p x) ↔ f.r (f.r x) ≠ x := by
  constructor
  · exact fun h => h _ rfl
  intro h y m z
  rcases f.two z m.symm with e|e
  · subst x; exact h z
  rw [e,z] at h
  exact h rfl

theorem kept (l : f.r (f.r x) ≠ x) : f.keep x :=
  ⟨fun h => l ((congrArg f.r h).trans h),.inl l⟩

theorem skipped (n : ¬f.keep x) : f.r (f.r x) = x :=
  Classical.byContradiction (fun v => n (f.kept v))

theorem opposite (m : f.r x ≠ x) (h : f.r (f.r x) = x) :
    f.keep (f.r x) ↔ ¬f.keep x := by
  have t : f.rank (f.r x) ≠ f.rank x := fun u => m (f.distinct u)
  simp [keep,h,m,Ne.symm m]
  omega

theorem alternative (a : ¬f.keep x) (m : f.r x ≠ x) : f.keep (f.r x) :=
  (f.opposite m (f.skipped a)).mpr a

theorem singleton (a : ¬f.keep x) (b : ¬f.keep (f.prev x)) : f.r x = x := by
  apply Classical.byContradiction
  intro m
  have z : f.prev x = f.r x := f.order.perm ((f.pred x).trans (f.skipped a).symm)
  rw [z] at b
  exact b (f.alternative a m)

theorem prev_keep (n : f.r (f.r x) ≠ x) : f.keep (f.prev x) :=
  f.kept ((f.big_at _).mp (by rw [f.prev_site]; exact (f.big_at _).mpr n))

theorem unique_skip (s : site f.p x = site f.p y) (h : ¬f.keep x) (k : ¬f.keep y) :
    x = y := by
  rcases f.two (f.skipped k) s with g|g
  · exact g
  subst x
  exact Classical.byContradiction (fun m => h (f.alternative k m))

end Frame
end Reach.Ports
