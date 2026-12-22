module
public import Planar.QMonge
public import Planar.QChange

@[expose] public section

namespace Planar.QCircuit.Layout
open Planar.Target Planar.QOrder
open scoped Classical
variable {V D F : Type} {n f h m g : Nat} {A : Layout V D} {face : D → F}
  {w w' : D → Nat} {δ δ' : V → V → Nat} {a b v t x : V} {d e : D} {i j k l : Nat}

namespace Distances
variable (E : A.Distances w δ)
include E

theorem first_part (q : Via δ v a x) (h : A.Uses w δ x d a) : A.Uses w δ v d a := by
  have := E.triangle (A.End d) x v
  have := E.triangle a (A.vertex d) v
  have := E.forward d v
  unfold Via Uses at *
  omega

theorem last_part (q : Via δ v a x) (h : A.Uses w δ v d x) : A.Uses w δ v d a := by
  have := E.triangle a x (A.vertex d)
  have := E.triangle a (A.vertex d) v
  have := E.forward d v
  unfold Via Uses at *
  omega

end Distances

noncomputable def flag (A : Layout V D) (w : D → Nat) (δ : V → V → Nat) (x z : V) (d : D) :=
  light (A.Uses w δ z d x)

noncomputable def field (I : Index D h) (A : Layout V D) (w : D → Nat) (δ : V → V → Nat)
    (f : D → Int) (x z : V) := pairSum I (A.flag w δ x z) f

namespace Model
variable (C : A.Model face n h f w δ)
include C

theorem on_tree (p : A.sent w δ a v d ≠ 0) : (C.tree v).on d := by
  rcases (C.E.sent_ne C.G.toValid C.c ..).mp p with u|u
  · exact .inl ((C.E.uses_iff (C.directed v) ..).mp u).1
  · exact .inr ((C.E.uses_iff (C.directed v) ..).mp u).1

theorem subpath {y z : V} (le : ∀ d, A.Uses w δ z d y → A.Uses w δ v d a)
    (hit : A.sent w δ y z d ≠ 0) : A.sent w δ a v d ≠ 0 :=
  (C.E.sent_ne C.G.toValid C.c ..).mpr (((C.E.sent_ne C.G.toValid C.c ..).mp hit).imp
    (le _) (le _))

theorem split_flow (q : Via δ v a x) (d : D) :
    A.sent w δ a v d = A.sent w δ a x d + A.sent w δ x v d := by
  let p e := A.sent w δ a v e - A.sent w δ a x e - A.sent w δ x v e
  have cur : A.Circulation C.G.darts p := by
    refine ⟨((sent_anti C.G.toValid w δ a v).sub
      (sent_anti C.G.toValid w δ a x)).sub (sent_anti C.G.toValid w δ x v),?_⟩
    intro u
    unfold p
    rw [pair_sub,pair_sub,C.E.pairing C.G.toValid C.c,C.E.pairing C.G.toValid C.c,
      C.E.pairing C.G.toValid C.c]
    omega
  have sub (e) (z : p e ≠ 0) : (C.tree v).on e := by
    apply C.on_tree (a:=a)
    intro bad
    have i : A.sent w δ a x e = 0 := Classical.byContradiction
      (fun h => C.subpath (fun _ => C.E.first_part q) h bad)
    have j : A.sent w δ x v e = 0 := Classical.byContradiction
      (fun h => C.subpath (fun _ => C.E.last_part q) h bad)
    exact z (by simp [p,bad,i,j])
  have := cur.tree C.G.toValid sub d
  unfold p at this
  omega

theorem split_flag (q : Via δ v a x) (d : D) :
    A.flag w δ a v d = A.flag w δ a x d + A.flag w δ x v d := by
  have c := C.split_flow q d
  have p := C.E.sent_one C.G.toValid C.c a x d
  have r := C.E.sent_one C.G.toValid C.c x v d
  have u := C.E.sent_one C.G.toValid C.c a v d
  have left := C.E.first_part (d:=d) q
  have right := C.E.last_part (d:=d) q
  simp only [←C.E.sent_pos C.G.toValid C.c] at left right
  simp only [flag,light,←C.E.sent_pos C.G.toValid C.c]
  split <;> split <;> split <;> omega

theorem split_field (q : Via δ v a x) (f : D → Int) :
    field C.G.darts A w δ f a v =
      field C.G.darts A w δ f a x + field C.G.darts A w δ f x v := by
  have h := funext (C.split_flag q)
  rw [field,h,pair_add]
  rfl

theorem exchange_field (p : Meets δ a v b t) (eq : δ a t + δ b v = δ a v + δ b t)
    (f : D → Int) :
    field C.G.darts A w δ f a t + field C.G.darts A w δ f b v =
      field C.G.darts A w δ f a v + field C.G.darts A w δ f b t := by
  obtain ⟨x,l,r⟩ := p
  obtain ⟨p,q⟩ := exchange_equal C.E l r eq
  rw [C.split_field p,C.split_field q,C.split_field l,C.split_field r]
  omega

end Model
end Planar.QCircuit.Layout
