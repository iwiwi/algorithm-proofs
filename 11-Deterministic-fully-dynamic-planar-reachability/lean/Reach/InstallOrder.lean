module
public import Reach.Retag

@[expose] public section

/-! Recut all face walks to agree with a specified list of marks
in the right cyclic order. -/
namespace Reach.Tape
open Flux
variable {V J E F X : Type} [DecidableEq V] [DecidableEq J] [DecidableEq E]
    {p : Ends V E} {d : Ends F E} {i : F → J} {r : Dart E → Dart E} {L : List E}
    {a : Signal V} {k : Signal E} {g : X → X} {u : X → Dart E}
    {arc : X → List (Dart E)} {seq : J → List X}

theorem recut_book (o : Region p d r i a k L)
    (z : Gates p a k u) (c : Compression (spin r k) u g arc)
    (order : ∀ j, Loop g (anchor (relabel d i) u) j (seq j)) :
    ∃ rings, Book p (relabel d i) r a k rings ∧
      ∀ j, seq j ≠ [] → rings j = (seq j).flatMap arc := by
  classical
  obtain ⟨base,t⟩ := o.book
  have pick (j : J) : ∃ w, Visits p (relabel d i) a j w ∧
      (w = [] ∨ ∃ x, Ring (spin r k) x w) ∧ (seq j ≠ [] → w = (seq j).flatMap arc) := by
    rcases (order j).circle with m|⟨b,y⟩
    · exact ⟨base j,t.visits j,t.order j,fun h => (h m).elim⟩
    · have start := ((order j).full b).mp y.start
      obtain ⟨w,q⟩ := exists_ring _ (spin_inj o.rot k) _ (all_slots o.labels) (u b)
      obtain ⟨v,_,v',eq⟩ := face_loop o z c start q
      rw [v'.unique y] at eq
      exact ⟨w,o.visits ⟨(z.inside b).1,start⟩ q,.inr ⟨_,q⟩,fun _ => eq⟩
  exact ⟨fun j => Classical.choose (pick j),
    ⟨fun j => (Classical.choose_spec (pick j)).1,fun j => (Classical.choose_spec (pick j)).2.1⟩,
    fun j => (Classical.choose_spec (pick j)).2.2⟩

end Reach.Tape
namespace Reach.Tape
open Flux Words Ribbons Contours
variable {E F J K : Type} [DecidableEq F] [DecidableEq K]
    {p : Ends Nat E} {d : Ends F E} {r : Dart E → Dart E} {L : List E}
    {q : Ends Nat J} {c : Ends K J} {s : Dart J → Dart J} {A : List J}
    {R : Panel p d r L} {S : Panel q c s A} {b : Bool} {u : E → J}
namespace Mirror
variable (m : Mirror R S u b)
include m

variable [DecidableEq E] [DecidableEq J]
omit m in
abbrev Page (R : Panel p d r L) (S : Panel q c s A) (u : E → J) (b : Bool) :=
  Survey q c s A S.area S.keep (newPins R u b)

omit m in
structure Recut (R : Panel p d r L) (S : Panel q c s A) (u : E → J) (b : Bool)
    (z : Page R S u b) : Prop where
  index : z.index = S.page.index
  two : z.two = R.page.two
  band : ∀ i, z.band i = orderList b (R.page.band i)

theorem install (whole : ∃ l : List K, Universe l) :
    ∃ z : Page R S u b, Recut R S u b z := by
  obtain ⟨W,h⟩ := whole
  obtain ⟨f,t,n,eq⟩ := assign_names h R.page.choice m.tags
  have o := S.page.region
  obtain ⟨g,l,C⟩ := compress _ (spin_inj o.rot S.keep) _ (all_slots o.labels) _ m.gates.inj
  obtain ⟨v,y,e⟩ := assign_cycles R.page.order m.tags
    (b := b) (g := g) (fun z x => (m.forward C z x).1) (fun z x => (m.backward C z x).1) eq
  obtain ⟨w,u',r'⟩ := recut_book o m.gates C y
  let z : Page R S u b := ⟨_,o,m.gates,m.inject_home,g,l,C,w,u',v,y,r',f,_,t,n⟩
  refine ⟨z,rfl,rfl,?_⟩
  intro i
  change rows f R.page.two v i = orderList b (rows R.page.f R.page.two R.page.seq i)
  unfold rows
  split
  · cases b <;> simp [orderList]
  · exact e _

end Mirror
end Reach.Tape
