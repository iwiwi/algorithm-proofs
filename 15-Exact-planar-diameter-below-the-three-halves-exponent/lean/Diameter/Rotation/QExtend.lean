module

public import Diameter.Rotation.QSubmap

@[expose] public section

/- Adapted from the rotation-system library in
   Breaking the Two-Thirds Barrier for Online Dynamic Planar Distances
   (Apache License 2.0). Modified for Lean 4.37 and the module system.
   See NOTICE and LICENSE. -/

namespace Planar.QCircuit.Layout
open Planar.Target
open scoped Classical

variable {V D F : Type} {A : Layout V D} {face : D → F} {n h f : Nat}

namespace Restriction
variable (s : A.Restriction face)

def Agrees (a : s.small.Tree) (t : A.Tree) := ∀ d : s.Dart, a.on d ↔ t.on d.val

noncomputable def height (a : s.small.Tree) (t : A.Tree) (r : t.root = a.root.val)
    (x : V) : Nat :=
  if hx : A.Active s.keep x then a.depth ⟨x,hx⟩
  else height a t r (t.parent x) + 1
termination_by t.depth x
decreasing_by
  apply t.less
  intro eq
  exact hx (by rw [eq,r]; exact a.root.property)

noncomputable def attach (a : s.small.Tree) (t : A.Tree) (r : t.root = a.root.val) : A.Tree where
  dual := s.ok.dual
  root := a.root.val
  pick x := if hx : A.Active s.keep x then (a.pick ⟨x,hx⟩).val else t.pick x
  origin x := by
    split
    · exact congrArg Subtype.val (a.origin _)
    · exact t.origin x
  depth := s.height a t r
  zero := by rw [height,dite_eq_left a.root.property]; exact a.zero
  rise x ne := by
    by_cases hit : A.Active s.keep x
    · rw [dite_eq_left hit,height,dite_eq_left hit]
      let v : s.Vertex := ⟨x,hit⟩
      have p : A.Active s.keep (A.End (a.pick v).val) := (a.parent v).property
      rw [height,dite_eq_left p]
      exact a.rise v (fun e => ne (congrArg Subtype.val e))
    · rw [dite_eq_right hit,height,dite_eq_right hit]; rfl

theorem agrees (a : s.small.Tree) (t : A.Tree) (r : t.root = a.root.val) :
    s.Agrees a (s.attach a t r) := by
  have eq (d : s.Dart) : a.Up d ↔ (s.attach a t r).Up d.val := by
    have p : A.Active s.keep (A.vertex d.val) := (s.origin d).property
    unfold Tree.Up
    change _ ↔ A.vertex d.val ≠ a.root.val ∧
      (if hx : A.Active s.keep (A.vertex d.val) then
        (a.pick ⟨_,hx⟩).val else t.pick _) = d.val
    rw [dite_eq_left p]
    exact ⟨fun h => ⟨fun k => h.1 (Subtype.ext k),congrArg Subtype.val h.2⟩,
      fun h => ⟨fun k => h.1 (congrArg Subtype.val k),Subtype.ext h.2⟩⟩
  exact fun d => or_congr (eq d) (eq (s.rev d))

theorem extend (G : A.Sphere face n h f) (a : s.small.Tree) :
    ∃ t : A.Tree, s.Agrees a t ∧ ∃ u : (A.mirror face).Tree, Pair t u := by
  obtain ⟨q,hq,_,_⟩ := bfs s.ok (full s.ok) (fun _ => Iff.rfl) a.root.val
  let t := s.attach a q hq
  obtain ⟨u,_,pair⟩ := coTree G t (face (t.pick t.root))
  exact ⟨t,s.agrees a q hq,u,pair⟩

theorem avoids (I : Index D h) {a : s.small.Tree} {t : A.Tree} (inc : s.Agrees a t)
    {x : V} (gone : ¬ s.keep (t.pick x)) (e : s.Dart) :
    t.Under x (A.vertex e.val) = t.Under x (A.End e.val) := by
  let L (v : s.Vertex) := t.Under x v.val
  have quiet : ∀ d : s.Dart, a.on d → (L (s.small.vertex d) ↔ L (s.small.End d)) := by
    intro d on
    exact Iff.of_eq (t.aside ((inc d).mp on) (by
      rintro (eq|eq)
      · exact gone (eq ▸ d.property)
      · exact gone ((s.sym _).mpr (eq ▸ d.property))))
  exact propext (uniform (a.spans (s.valid I)) quiet (s.origin e) (s.origin (s.rev e)))

end Restriction
end Planar.QCircuit.Layout
