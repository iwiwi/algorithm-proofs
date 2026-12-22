module
public import Reach.OrbitCut

@[expose] public section

/-! A connected vertex region of the full drawing. The filtered
dart orbits give facial words with exactly the correct multiplicities,
even when there are bridges, multiple marks or no surviving edges. -/
namespace Reach.Tape
open Flux Words

variable {E V F J : Type} {r : Dart E → Dart E} {k : Signal E}
    {p : Ends V E} {d : Ends F E} {i : F → J} {L : List E}
    {x y : Dart E} {w : List (Dart E)} {a : Signal V} {j : J}

structure Region [DecidableEq V] [DecidableEq J] (p : Ends V E)
    (d : Ends F E) (r : Dart E → Dart E) (i : F → J) (a : Signal V)
    (k : Signal E) (L : List E) : Prop where
  rot : Orders p d r
  classify : Collapse d L k i
  distinct : L.Nodup
  plane : Plane p (relabel d i) (L.filter k)
  labels : ∀ e, e ∈ L
  inhabit : ∃ v, a v = true
  kept : ∀ x, k x.1 = true → a (site p x) = true
  connected : ∀ x y, a x = true → a y = true → Path (whole p (L.filter k)) x y

def inFace (p : Ends V E) (D : Ends J E) (a : Signal V) (j : J) (x : Dart E) :=
  a (site p x) = true ∧ site D x = j

def Visits (p : Ends V E) (D : Ends J E) (a : Signal V) (j : J) (w : List (Dart E)) :=
  w.Nodup ∧ ∀ x, x ∈ w ↔ inFace p D a j x

variable [DecidableEq V] [DecidableEq J]

theorem Region.invariant (o : Region p d r i a k L) (x : Dart E)
    (live : a (site p x) = true) : a (site p (spin r k x)) = true := by
  cases bit : k x.1
  · rw [stays o.rot bit]; exact live
  · rw [spin,o.rot.tail,move,ite_eq_left bit]
    exact o.kept (twin x) bit

theorem Region.stays (o : Region p d r i a k L)
    (start : inFace p (relabel d i) a j x) (path : Path (Step (spin r k)) x y) :
    inFace p (relabel d i) a j y := by
  refine ⟨?_,(face_path o.rot o.classify o.labels path).symm.trans start.2⟩
  induction path with
  | nil => exact start.1
  | step _ eq ih => exact eq ▸ o.invariant _ ih

variable [DecidableEq E]

theorem Region.follow (o : Region p d r i a k L)
    (u : inFace p (relabel d i) a j x) (v : inFace p (relabel d i) a j y) :
    Path (Step (spin r k)) x y :=
  around_face o.rot o.classify o.labels o.distinct o.plane
    (o.connected _ _ u.1 v.1) (u.2.trans v.2.symm)

theorem Region.visits (o : Region p d r i a k L)
    (start : inFace p (relabel d i) a j x) (e : Ring (spin r k) x w) :
    Visits p (relabel d i) a j w :=
  ⟨e.once,fun _ => e.mem.trans ⟨o.stays start,o.follow start⟩⟩

theorem Region.incidence (o : Region p d r i a k L)
    (h : Visits p (relabel d i) a j w) :
    (read k w).Perm (star (relabel d i) j (L.filter k)) := by
  apply List.perm_iff_count.mpr
  intro e
  rw [count_read,h.1.count,h.1.count]
  by_cases on : k e = true
  · rw [Ribbons.star_count o.plane.distinct (List.mem_filter.mpr ⟨o.labels _,on⟩)]
    have s := o.kept (e,false) on
    have t := o.kept (e,true) on
    simp [site] at s t
    simp [h.2,inFace,site,s,t,on]
  · rw [ite_eq_right on,List.count_eq_zero_of_not_mem]
    intro m
    exact on (List.mem_filter.mp ((star_mem _ _ _ _).mp m).1).2

structure Book (p : Ends V E) (D : Ends J E) (r : Dart E → Dart E) (a : Signal V)
    (k : Signal E) (rings : J → List (Dart E)) : Prop where
  visits : ∀ j, Visits p D a j (rings j)
  order : ∀ j, rings j = [] ∨ ∃ x, Ring (spin r k) x (rings j)

omit [DecidableEq E] in
theorem Book.tour (o : Region p d r i a k L) {rings}
    (b : Book p (relabel d i) r a k rings) (j : J) :
    ∃ x, Walk p x x (read k (rings j)) := by
  rcases b.order j with e|⟨x,h⟩
  · obtain ⟨z,m⟩ := o.inhabit
    rw [e]; exact ⟨_,.nil z⟩
  · exact ⟨_,walking o.rot h.line⟩

theorem Region.book (o : Region p d r i a k L) :
    ∃ rings, Book p (relabel d i) r a k rings := by
  classical
  have pick (j : J) : ∃ w, Visits p (relabel d i) a j w ∧
      (w = [] ∨ ∃ x, Ring (spin r k) x w) := by
    by_cases h : ∃ x, inFace p (relabel d i) a j x
    · obtain ⟨x,b⟩ := h
      obtain ⟨w,t⟩ := exists_ring _ (spin_inj o.rot k) _ (all_slots o.labels) x
      exact ⟨w,o.visits b t,.inr ⟨x,t⟩⟩
    exact ⟨[],⟨by simp,fun z => ⟨fun m => False.elim (by simp at m),
      fun m => False.elim (h ⟨z,m⟩)⟩⟩,.inl rfl⟩
  exact ⟨fun j => Classical.choose (pick j),
    fun j => (Classical.choose_spec (pick j)).1,
    fun j => (Classical.choose_spec (pick j)).2⟩

theorem Region.tours (o : Region p d r i a k L) {rings}
    (b : Book p (relabel d i) r a k rings) :
    Tours p (relabel d i) (L.filter k) (fun j => read k (rings j)) :=
  ⟨b.tour o,fun j => o.incidence (b.visits j)⟩

end Reach.Tape
