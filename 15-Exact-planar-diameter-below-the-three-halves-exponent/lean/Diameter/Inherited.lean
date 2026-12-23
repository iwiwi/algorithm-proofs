module

public import Diameter.Records

@[expose] public section

/-!
# Persistence of terminal status

A goal introduced on the rim of a patch occurs on a rim at every finer
scale. At the last scale it is a terminal in every piece containing it,
even when it is shared by several descendants.
-/

namespace Diameter.Carve

open Planar.QCircuit

variable {X Y F : Type} {G : Layout X Y} {u v w : Patch G} {x : X}
  {xs : List (Patch G)} {g : Layer G} {L M k r d h : Nat}
  {rs : List Nat} {gs : List (Layer G)}

def Mark (xs : List (Patch G)) (x : X) := ∃ u ∈ xs, u.marked x

theorem meets (sep : xs.Pairwise Meet) (a : v ∈ xs) (b : w ∈ xs) (ne : v ≠ w) :
    Meet v w := by
  induction xs with
  | nil => contradiction
  | cons u us ih =>
    obtain ⟨e,p⟩ := List.pairwise_cons.mp sep
    rcases List.mem_cons.mp a with rfl|t
    · exact e _ ((List.mem_cons.mp b).resolve_left (Ne.symm ne))
    rcases List.mem_cons.mp b with rfl|z
    · exact fun x l r => (e _ t x r l).symm
    exact ih p t z

theorem Mark.here (m : Mark xs x) (sep : xs.Pairwise Meet) (a : v ∈ xs)
    (inside : v.inside x) : v.marked x := by
  obtain ⟨w,b,h⟩ := m
  by_cases e : v = w
  · exact e.symm ▸ h
  obtain ⟨d,_,rfl⟩ := h
  exact (meets sep a b e _ inside (w.belongs d)).1

theorem Mark.along (m : Mark (parents g) x) (t : Refines r L d h g) : Mark (children g) x := by
  obtain ⟨v,m,p⟩ := m
  obtain ⟨a,h,rfl⟩ := List.mem_map.mp m
  have present : a.parent.inside x := by
    obtain ⟨d,_,rfl⟩ := p
    exact a.parent.belongs d
  obtain ⟨b,s,e⟩ := (t a h).members.vertices x present
  exact ⟨b,List.mem_flatMap.mpr ⟨a,h,s⟩,(t a h).members.inherit_marks b s x e p⟩

def bottom : List (Patch G) → List (Layer G) → List (Patch G)
  | xs, [] => xs
  | _, g::gs => bottom (children g) gs

theorem Chain.descend (q : Chain u L M k r d xs rs gs) (m : Mark xs x) :
    Mark (bottom xs gs) x := by
  induction q with
  | nil => exact m
  | cons _ _ a _ ih => exact ih (m.along a)

theorem Chain.family (q : Chain u L M k r d xs rs gs) : Family u (bottom xs gs) := by
  induction q with
  | nil h => exact h.family
  | cons _ _ _ _ ih => exact ih

theorem Chain.atEnd (q : Chain u L M k r d xs rs gs) (m : Mark xs x)
    (member : v ∈ bottom xs gs) (inside : v.inside x) : v.marked x :=
  (q.descend m).here q.family.separate member inside

theorem Chain.head (q : Chain u L M k r d xs rs gs) : Budget u r L d M k xs := by
  cases q with
  | nil h => exact h
  | cons h _ _ _ => exact h

open Opening

theorem onRim {n k : Nat} {o : Origin G} {face : Y → F} {s : Gallery v face n}
    (a : v ∈ xs) (t : Packet s o k) (i : Fin t.l.sites.b) :
    Mark xs (t.l.source i).val := by
  let z := t.l.sites.ix.val i
  have hit : v.p.region.hole (v.p.face z.val) := by rw [z.property.1];exact t.live
  exact ⟨v,a,z.val,hit,rfl⟩

theorem Chain.inherited {n bits : Nat} {o : Origin G} {face : Y → F} {s : Gallery v face n}
    (q : Chain u L M k r d xs rs gs)
    (a : v ∈ xs) (t : Packet s o bits) (i : Fin t.l.sites.b)
    (m : w ∈ bottom xs gs) (h : w.inside (t.l.source i).val) :
    w.marked (t.l.source i).val := q.atEnd (onRim a t i) m h

end Diameter.Carve
