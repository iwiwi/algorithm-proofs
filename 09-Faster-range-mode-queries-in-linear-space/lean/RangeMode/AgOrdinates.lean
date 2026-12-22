module

public import RangeMode.AgGeometry

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Sweep (Pool)

variable {I : Type} {e : Env I} {a : I → Band.Params} {A : I → List Nat}
  {z : ∀ i, Geometry (a i)} {x y k : I → Nat}

theorem Geometry.left_lt {a : Band.Params} (z : Geometry a) (r : Bool) {x y : Nat}
    (hx : x<a.G) (hy : y<a.G) : (z.grid.z r).left x y<a.G := by
  cases r
  · exact hx
  exact hy

theorem Geometry.right_lt {a : Band.Params} (z : Geometry a) (r : Bool) {x y : Nat}
    (hx : x<a.G) (hy : y<a.G) : (z.grid.z r).right x y<a.G := by
  cases r
  · exact hy
  exact hx

theorem SurveyGrid.pivot (h : SurveyGrid e a A z) (r : Bool)
    (hx : Know e x) (hi : ∀ i, x i<(a i).G) (hy : Know e y) (hl : ∀ i, y i<(a i).G) :
    Know e (fun i => ((z i).grid.z r).pivot ((a i).common.P (A i)) (x i) (y i)) :=
  h.atPair (h.left r hx hy) (fun i => (z i).left_lt r (hi i) (hl i))
    (h.right r hx hy) (fun i => (z i).right_lt r (hi i) (hl i))

theorem forwardOrdinate (p : Bool) (x : Nat) :
    (↑(if p then x+4 else 0) : Int)=(if p then (x:Int)+4 else 0) := by split <;> omega

theorem reverseOrdinate (p : Bool) (x n : Nat) :
    (0:Int)-↑(if p then x else n+8)=(if p then -(x:Int) else -(n:Int)-8) := by
  split <;> omega

theorem SurveyGrid.ordinate (h : SurveyGrid e a A z) (r : Bool)
    (hx : Know e x) (hi : ∀ i, x i<(a i).G) (hk : Know e k) :
    RingEval e (fun i => ((z i).grid.z r).y ((a i).common.P (A i)) (x i) (k i))
      (fun i => (a i).Z) := by
  have ha := h.active hx hi hk
  have hq := h.quot hx hi hk
  cases r with
  | false =>
    have hp := hq.add (h.lit 4 (by decide)) (h.broad (fun i => by
      have := h.quotBound i (x i) (k i); have := N16 (a i); omega))
    apply ((ha.choose hp (Know.zero _)).residueNat.eval _).congr
    intro i; exact forwardOrdinate _ _
  | true =>
    have hm := h.N.add (h.lit 8 (by decide)) (h.broad (fun i => by
      have := N16 (a i); omega))
    have hu := ((ha.atTime _).and (h.free hx hi hk)).choose hq hm
    apply (((RingKnow.zero _).eval _).sub hu.residueNat).congr
    intro i
    exact reverseOrdinate _ _ _

theorem SurveyGrid.yBound (h : SurveyGrid e a A z) (r : Bool) (i : I) (x k : Nat) :
    let y := ((z i).grid.z r).y ((a i).common.P (A i)) x k;
    -((a i).N : Int)-8≤y ∧ y≤((a i).N : Int)+4 := by
  have hm := h.quotBound i x k
  change ((z i).grid.z r).a.b.quotient ((a i).common.P (A i)) x k≤(a i).N at hm
  have he : 2^((z i).grid.z r).a.b.p.l=(a i).N := rfl
  dsimp only [Sweep.Zone.y]; rw [he]
  split <;> split <;> omega

end RangeMode.AG
