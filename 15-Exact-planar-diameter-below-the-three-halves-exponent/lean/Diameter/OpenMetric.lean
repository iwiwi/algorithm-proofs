module

public import Diameter.EmptyFace

@[expose] public section

/-!
# Distances in the opened rotation system

The length of every incidence is copied from the padded map.
We keep all padding for metric algorithms but will only ask
questions with genuine endpoints.
-/

namespace Diameter.Opening

open Planar.QCircuit Islands Multiple

variable {X Y F C : Type} {G : Layout X Y} {u : Patch G} {face : Y → F}
  {n h f m : Nat} {a : Atlas u} {v : Node u → C} {g : Cell u F → C}
  {w : Y → Int} {x y : Node u} {d : Int}

def charge (u : Patch G) (w : Y → Int) : Edge u → Int
  | .inl y => w y
  | .inr d => w (G.rev (u.dart d))

def opened (a : Atlas u) (w : Y → Int) := network a.model (charge u w)

theorem positive (wok : ∀ y, 0 ≤ w y) (e : Edge u) : 0 ≤ charge u w e := by
  cases e <;> exact wok _

theorem projected (S : G.Valid face) (p : Walk (opened a w) x y d) :
    Walk (network G w) (project u x) (project u y) d := by
  induction p with
  | nil => exact .nil _
  | step h _ ih =>
    apply Walk.step _ ih
    obtain ⟨e,rfl,rfl,rfl⟩ := h
    cases e with
    | inl y => exact ⟨y,(a.finish y).symm,(a.maps y).symm,rfl⟩
    | inr q =>
      refine ⟨G.rev (u.dart q),?_,?_,rfl⟩
      · rw [Layout.End,S.dual]
        exact (a.maps _).symm
      change G.vertex (G.rev (u.dart q)) = G.vertex (u.dart (u.p.A.next q))
      rw [←u.sits.head,Layout.next_vertex u.p.G.toValid,Layout.End,u.sits.head,u.sits.rev]

theorem flat (t : Labels a.model (Atlas.region u face) v g) (p : Walk (opened a w) x y d) :
    v x = v y := by
  induction p with
  | nil => rfl
  | step h _ ih =>
    obtain ⟨e,rfl,rfl,_⟩ := h
    exact (t.edge e).symm.trans ih

namespace Part

variable (t : Labels a.model (Atlas.region u face) v g) {i : C}
  {l r : Fiber v i}

def cost (w : Y → Int) (d : Islands.Dart a.model v i) := charge u w d.val

theorem from_disk (p : Walk (network (t.home i) (cost w)) l r d) :
    Walk (opened a w) l.val r.val d := by
  induction p with
  | nil => exact .nil _
  | step h _ ih =>
    obtain ⟨e,rfl,rfl,rfl⟩ := h
    exact .step ⟨e.val,rfl,rfl,rfl⟩ ih

theorem to_disk (p : Walk (opened a w) x y d) (hx : i = v x) (hy : i = v y) :
    Walk (network (t.home i) (cost w)) ⟨x,hx⟩ ⟨y,hy⟩ d := by
  induction p with
  | nil => exact .nil _
  | step h _ ih =>
    obtain ⟨e,rfl,rfl,rfl⟩ := h
    have atHead := hx.trans (t.edge e).symm
    exact .step ⟨⟨e,atHead⟩,rfl,rfl,rfl⟩ (ih atHead hy)

theorem shortest :
    Shortest (network (t.home i) (cost w)) l r d ↔ Shortest (opened a w) l.val r.val d := by
  constructor
  · rintro ⟨p,q⟩
    exact ⟨from_disk _ p,fun _ s => q _ (to_disk _ s l.property r.property)⟩
  rintro ⟨p,q⟩
  exact ⟨to_disk _ p l.property r.property,fun _ s => q _ (from_disk _ s)⟩

end Part

end Diameter.Opening
