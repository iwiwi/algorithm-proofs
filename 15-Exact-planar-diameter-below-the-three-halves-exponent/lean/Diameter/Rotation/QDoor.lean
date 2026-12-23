module

public import Diameter.Rotation.QEuler
public import Diameter.Rotation.QSupport

@[expose] public section

/- Adapted from the rotation-system library in
   Breaking the Two-Thirds Barrier for Online Dynamic Planar Distances
   (Apache License 2.0). Modified for Lean 4.37 and the module system.
   See NOTICE and LICENSE. -/

namespace Planar.QCircuit.Layout
open Planar.Target
variable {V F D : Type} {n h f : Nat} {A : Layout V D} {face : D → F}
  {a : A.Tree} {d e : D} {x y z : V}

namespace Tree

/-- First edge from a vertex towards a target in the tree. -/
def Door (a : A.Tree) (d : D) (y : V) :=
  ∃ x, x ≠ a.root ∧ A.Edge d (a.pick x) ∧ a.Under x (A.vertex d) ≠ a.Under x y

theorem Door.up (p : a.Door d y) (k : a.Up d) : ¬ a.Under (A.vertex d) y := by
  obtain ⟨x,nx,ed,t⟩ := p
  have w := (a.separate nx (.inl k)).mpr ed
  have h := (a.separate_up k _).mp w
  subst x
  exact fun q => t (propext ⟨fun _ => q,fun _ => .self⟩)

theorem Door.down (p : a.Door d y) (k : a.Up (A.rev d)) : a.Under (A.End d) y := by
  obtain ⟨x,nx,ed,t⟩ := p
  have w := (a.separate nx (.inr k)).mpr ed
  have b : a.Under x (A.vertex (A.rev d)) ≠ a.Under x (A.End (A.rev d)) := by
    rw [End,a.dual]
    exact Ne.symm w
  have h := (a.separate_up k _).mp b
  change x = A.End d at h
  subst x
  have v : ¬a.Under (A.End d) (A.vertex d) :=
    fun q => w (propext ⟨fun _ => .self,fun _ => q⟩)
  exact Classical.byContradiction fun no => t (propext (iff_of_false v no))

theorem Door.toward (p : a.Door d y) (k : a.Up (A.rev d)) :
    a.Under (A.vertex d) y := by
  have h : a.parent (A.End d) = A.vertex d := by
    rw [parent,show a.pick (A.End d) = A.rev d from k.2,End,a.dual]
  have t : a.Under (A.vertex d) (A.End d) := .child _ k.1 (h.symm ▸ .self)
  exact t.trans (p.down k)

theorem Door.on (p : a.Door d y) : a.on d := by
  obtain ⟨x,nx,ed,_⟩ := p
  rcases ed with rfl|rfl
  · exact .inl (a.up_pick nx)
  · exact (a.sym _).mp (.inl (a.up_pick nx))

theorem Door.one (p : a.Door d y) (q : a.Door e y) (k : A.vertex d = A.vertex e) : d = e := by
  rcases p.on with u|u <;> rcases q.on with v|v
  · exact u.2.symm.trans ((congrArg a.pick k).trans v.2)
  · exact False.elim (p.up u (k.symm ▸ q.toward v))
  · exact False.elim (q.up v (k ▸ p.toward u))
  · have eq (r : D) (h : a.Up (A.rev r)) :
        a.depth (A.End r) = a.depth (A.vertex r)+1 := by
      rw [End,a.rise _ h.1,h.2,End,a.dual]
    have h : A.End d = A.End e :=
      (p.down u).same (q.down v) (by rw [eq d u,eq e v,k])
    have t : A.rev d = A.rev e := u.2.symm.trans ((congrArg a.pick h).trans v.2)
    rw [←a.dual d,←a.dual e,t]

theorem Door.away (p : a.Door d y) : A.vertex d ≠ y := by
  intro h
  obtain ⟨_,_,_,t⟩ := p
  exact t (congrArg _ h)

end Tree


variable {Q : F → Prop} {P : V → Prop} {c : D}

theorem Pair.door {b : (A.mirror face).Tree} (G : A.Sphere face n h f)
    (ab : Pair a b) (start : A.Cross face Q c)
    (one : ∀ u, b.on u → A.Cross face Q u → A.Edge u c)
    (p : A.Cross face Q d) (v : A.vertex d = A.vertex c) (ne : d ≠ c) :
    d = A.rev c ∨ a.Door d (A.End c) := by
  rcases ab.cover d with u|u
  · right
    rcases u with t|t
    · refine ⟨_,t.1,.inl t.2.symm,?_⟩
      have e := (ab.trace G.toValid G.darts start one t.1).mp (by rwa [t.2])
      rwa [←v] at e
    · refine ⟨_,t.1,.inr (by rw [t.2,G.dual]),?_⟩
      have e := (ab.trace G.toValid G.darts start one t.1).mp (by rw [t.2]; exact p.turn G.toValid)
      rwa [←v] at e
  · exact .inl ((one _ u p).resolve_left ne)

theorem Bond.degree (G : A.Sphere face n h f) (w : (A.mirror face).Bond Q)
    (start : A.Cross face Q c) (u : A.Cross face Q d) (v : A.Cross face Q e)
    (p : A.vertex d = A.vertex c) (q : A.vertex e = A.vertex c)
    (nd : d ≠ c) (ne : e ≠ c) : d = e := by
  obtain ⟨a,b,ab,one⟩ := w.pair G start
  rcases ab.door G start one u p nd with rfl|d'
  · rcases ab.door G start one v q ne with rfl|e'
    · rfl
    · exact False.elim (e'.away (q.trans p.symm))
  · rcases ab.door G start one v q ne with rfl|e'
    · exact False.elim (d'.away (p.trans q.symm))
    · exact d'.one e' (p.trans q.symm)

theorem Bond.face_degree (G : A.Sphere face n h f) (w : A.Bond P)
    (start : A.Cut P c) (u : A.Cut P d) (v : A.Cut P e)
    (p : face d = face c) (q : face e = face c)
    (nd : d ≠ c) (ne : e ≠ c) : d = e := by
  have H : ((A.mirror face).mirror A.vertex).Bond P := by rwa [twice G.toValid]
  exact H.degree G.mirror start u v p q nd ne

end Planar.QCircuit.Layout
