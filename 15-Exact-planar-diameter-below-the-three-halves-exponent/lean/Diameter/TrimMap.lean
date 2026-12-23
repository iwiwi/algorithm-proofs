module

public import Diameter.CheapLevels

@[expose] public section

/-!
# Computing the two colors after clipping a cycle

The two-component fill and the proof of agreement use the
combinatorial sphere argument adapted under Diameter/Rotation.
-/

namespace Diameter.Separator

open Planar.QCircuit Planar.QCircuit.Layout

variable {V D F : Type} {n h f k t : Nat} {A : Layout V D} {face : D → F}
  {a : A.Tree} {s : Stripe a face} {P : F → Prop} {p core : F → Bool}
  {x y : F} {e : D}

def fill (g : Data V D F n h f) (p : F → Bool) (x y : F) (k : Nat) :
    Meter (F → Bool) :=
  let d := g.A.mirror g.face
  let c := Components.group d g.faces g.darts p x k
  let u := Components.group d g.faces g.darts (fun x => !c.out x) y k
  ⟨fun z => !u.out z,c.work+u.work+3⟩

def fillCost (f h k : Nat) := 2*(Components.charge f h k+3)+3

def color (p : F → Bool) := fun x => p x = true

theorem fill_spec (S : A.Sphere face n h f) (cap : Separator.Fits n h f k)
    (q : ∀ z, p z = true ↔ P z) (px : P x) (ny : ¬P y) :
    let z := fill (data S) p x y k
    let B := color z.out
    (A.mirror face).Bond B ∧ B x ∧ ¬B y ∧
    (∀ d, A.Cross face B d → A.Cross face P d) ∧ z.work ≤ fillCost f h k := by
  let M := A.mirror face
  let c := Components.group M S.faces S.darts p x k
  let C := M.Component P x
  let T := M.Component (Layout.Neg C) y
  obtain ⟨g,w⟩ := Components.group_spec S.toValid.mirror S.faces S.darts x q cap.dual
  have q' (u : F) : (!c.out u) = true ↔ Layout.Neg C u := by
    simp only [Bool.not_eq_true',Bool.eq_false_iff]
    exact not_congr (g u)
  obtain ⟨l,z⟩ := Components.group_spec S.toValid.mirror S.faces S.darts y q' cap.dual
  have eq : color (fill (data S) p x y k).out = Layout.Neg T := by
    funext u
    have v := l u
    change ((!(Components.group M S.faces S.darts (fun x => !c.out x) y k).out u) = true) =
      Layout.Neg T u
    simp only [Bool.not_eq_true',Bool.eq_false_iff]
    exact congrArg Not (propext v)
  have cx : C x := Component.self _ px
  have ty : T y := Component.self _ (show Layout.Neg C y from fun h => ny h.2.1)
  have a : Layout.Neg T x := fun t => t.2.1 cx
  have b : ¬Layout.Neg T y := fun t => t ty
  have left := Component.complement S.toValid.mirror
    (Component.connected S.toValid.mirror P x) cx y
  have right : M.Connected (Layout.Neg (Layout.Neg T)) := by
    rw [show Layout.Neg (Layout.Neg T) = T by funext v; simp [Layout.Neg]]
    exact Component.connected S.toValid.mirror _ _
  dsimp only
  rw [eq]
  refine ⟨⟨left,right,Layout.change S.toValid.mirror a b⟩,a,b,?_,?_⟩
  · intro d u
    have h := (neg_cut M T d).mp u
    exact Component.sub S.toValid.mirror
      ((neg_cut M C d).mp (Component.sub S.toValid.mirror h))
  exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add w z) 3)
    (by unfold fillCost; omega)

def trim (g : Data V D F n h f) (p core : F → Bool) (u : F) (k : Nat) :=
  let x := Slots.pick g.faces (fun v => core v && p v) u
  let y := Slots.pick g.faces (fun v => core v && !p v) u
  (fill g (fun v => core v && p v) x.out y.out k).add (x.work+y.work+3)

def trimCost (f h k : Nat) := (4*f+2)+(4*f+2)+3 + fillCost f h k

theorem trim_spec (S : A.Sphere face n h f) (cap : Separator.Fits n h f k)
    (cy : Cycle a face P e) (b : Layout.Fits s P e) (u : F)
    (f0 : ∀ v, p v = true ↔ P v) (c0 : ∀ v, core v = true ↔ s.core v)
    (left : ∃ v, s.trim P v) (right : ∃ v, s.trim (Layout.Neg P) v) :
    let z := trim (data S) p core u k
    let B := color z.out
    (A.mirror face).Bond B ∧ s.Sub P B ∧ (∀ v, s.core v → B v = P v) ∧
    z.work ≤ trimCost f h k := by
  let l := fun v => core v && p v
  let r := fun v => core v && !p v
  have lq (v) : l v = true ↔ s.trim P v := by simp [l,c0,f0,Stripe.trim]
  have rq (v) : r v = true ↔ s.trim (Layout.Neg P) v := by
    simp [r,c0,f0,Stripe.trim,Layout.Neg,Bool.eq_false_iff]
  let x := (Slots.pick S.faces l u).out
  let y := (Slots.pick S.faces r u).out
  have h : s.trim P x := (lq _).mp (Slots.picked S.faces l u
    (by obtain ⟨v,t⟩ := left; exact ⟨v,(lq v).mpr t⟩))
  have t : s.trim (Layout.Neg P) y := (rq _).mp (Slots.picked S.faces r u
    (by obtain ⟨v,t⟩ := right; exact ⟨v,(rq v).mpr t⟩))
  obtain ⟨bond,yes,no,sub,work⟩ := fill_spec S cap lq h (fun q => t.2 q.2)
  let B := color (fill (data S) l x y k).out
  have sub' : s.Sub P B := sub
  refine ⟨bond,sub',?_,Nat.add_le_add_left work _⟩
  change ∀ v, s.core v → B v = P v
  let R := residue (s.trim P) B
  have first : ¬R x := fun ne => ne (propext ⟨fun _ => yes,fun _ => h⟩)
  intro v hv
  apply Classical.byContradiction
  intro diff
  have change : R v := by
    intro eq
    exact diff (by simpa only [Stripe.trim,hv,true_and] using eq.symm)
  obtain ⟨d,hb,hr⟩ := cy.meet b S.darts sub' sub'.remains
    (s.core_transition S h.1 t.1 yes no) (s.core_transition S hv h.1 change first)
  exact sub'.disjoint d hb hr

end Diameter.Separator
