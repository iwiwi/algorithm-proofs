module
public import Reach.DepthFamily

@[expose] public section

/-! A single integer denotes each leaf. The square gap at a tail is large enough for all its possible earlier heads, so tree branches need just two endpoints. -/
namespace Reach.DF
open Alg Word
variable {I J : Type} {Γ : Env I} {Δ : Env J} {π : J → I}
  {V X Y : Type} {E L R : Wave.Arcs} {c k i j x y z p u v w : Nat}

def quad (x : Nat) := x*x

def token (A : State) (u v : Nat) := quad (pre A u) + pre A v

def leafData (A : State) (p : Call) : LR.Leaf :=
  (pair p.1 p.2, token A p.1 p.2, pre A p.2)

def armData (A : State) (p : Call) : LR.Arm :=
  (pair p.1 p.2,pre A p.1, if pre A p.1 < pre A p.2 then
    (quad (pre A p.2),quad (post A p.2))
   else (token A p.1 p.2, token A p.1 p.2))

theorem quad_gap (h : x < y) (k : z < x) : quad x + z < quad y := by
  have u := Nat.mul_le_mul h h
  rw [Nat.succ_mul,Nat.mul_succ] at u
  unfold quad; omega

theorem quad_mono (h : x ≤ y) : quad x ≤ quad y := Nat.mul_le_mul h h

variable {A : State} {a : Branch A E} {e f : Back A E}

theorem low_token (e : Back A E) :
    quad x ≤ token A (tail e) (head e) ↔ x ≤ pre A (tail e) :=
  ⟨fun h => Nat.le_of_not_gt (fun g => Nat.not_lt_of_ge h (quad_gap g e.property.2.1)),
    fun h => Nat.le_trans (quad_mono h) (Nat.le_add_right ..)⟩

namespace View
variable (g : View A E)
include g

theorem high_token (h : has A x) (e : Back A E) :
    token A (tail e) (head e) ≤ quad (post A x) ↔ pre A (tail e) < post A x := by
  refine ⟨?_,fun l => Nat.le_of_lt (quad_gap l e.property.2.1)⟩
  intro p
  have t := g.no_end (g.returns e).last h
  by_cases m : post A x < pre A (tail e)
  · have u := Nat.mul_le_mul m m
    rw [Nat.succ_mul,Nat.mul_succ] at u
    unfold token quad at p; omega
  omega

theorem token_inj (p : token A (tail e) (head e) = token A (tail f) (head f)) : e=f := by
  have l : pre A (tail e) = pre A (tail f) := by
    apply Nat.le_antisymm
    · rw [←low_token f,←p]
      exact Nat.le_add_right ..
    rw [←low_token e,p]
    exact Nat.le_add_right ..
  have h := g.returns e
  have k := g.returns f
  refine back_eq (g.distinct h.last k.last l) (g.distinct h.first k.first ?_)
  unfold token at p; rw [l] at p; omega

theorem interval (a : Branch A E) (e : Back A E) :
    (LR.start (armData A a.val) ≤ LR.stamp (leafData A e.val) ∧
      LR.stamp (leafData A e.val) ≤ LR.stop (armData A a.val)) ↔ below a e := by
  let w := token A (tail e) (head e)
  let s := if pre A (src a) < pre A (dst a) then (quad (pre A (dst a)),quad (post A (dst a)))
    else (token A (src a) (dst a),token A (src a) (dst a))
  change (s.1 ≤ w ∧ w ≤ s.2) ↔ _
  rcases a.property with u|u
  · have r : child A (src a) (dst a) := u
    have k := (g.parent_edge r).2.1
    simp only [s,w,ite_eq_left k,low_token,g.high_token r.1]
    constructor
    · exact fun h => .inl ⟨r,r.1,(g.returns e).last,h⟩
    rintro (⟨_,h⟩|p)
    · exact h.2.2
    subst a
    exact False.elim (g.no_up _ r)
  let f : Back A E := ⟨a.val,u⟩
  have q : ¬pre A (src a) < pre A (dst a) := Nat.not_lt_of_ge (Nat.le_of_lt u.2.1)
  simp only [s,w,ite_eq_right q]
  constructor
  · intro h
    have m := g.token_inj (e:=f) (f:=e) (Nat.le_antisymm h.1 h.2)
    exact .inr (congrArg twig m)
  rintro (⟨r,_⟩|p)
  · exact False.elim (g.no_up f r)
  subst a
  exact ⟨Nat.le_refl _,Nat.le_refl _⟩
end View

end Reach.DF
