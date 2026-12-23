module

public import Diameter.AnchorScene

@[expose] public section

namespace Diameter.Cuts.Frame.Scene

open Planar.QCircuit Names Meter Growth

variable {X U : Type} {b m n N l L R Y s : Nat} {c : Cuts b m} {d : Cuts b n}
  {f : X → Fin b → Int} {w : U → Fin b → Int} {B : Book} {z : Sheets X n}
  {e : Scene X U c d N l} (a : e.Legal B z f w L R Y s) (i : Fin m)
include a

theorem Legal.costs :
    Scalar (e.a.k+Y) (c.len i) 1 ∧ Scalar (e.a.k+Y) (e.rows i).count 1 ∧
      Scalar (e.a.k+Y) (e.columns i).count 1 ∧ Scalar (e.a.k+Y) e.scale.names 1 := by
  have b (x) (l : x ≤ Y) := enlarged (Nat.le_trans l (Nat.le_add_left Y e.a.k))
  exact ⟨b _ (Nat.le_trans (a.len i) a.size),b _ (Nat.le_trans (a.left.bound i) a.count),
    b _ (Nat.le_trans (a.right.bound i) a.count),b _ a.price⟩

theorem Legal.fixed (y : Targets X) :
    (e.heavy i y (e.gaps i).out).fixed ≤ 1024 * Growth.base (e.a.k+Y)^4 := by
  obtain ⟨u,v,x,t⟩ := a.costs i
  have short := enlarged (Nat.le_trans (Nat.le_trans (a.partition i).small a.size)
    (Nat.le_add_left Y e.a.k))
  have close := enlarged (Nat.le_trans (Nat.le_trans (a.partition i).close a.size)
    (Nat.le_add_left Y e.a.k))
  simp only [Heavy.fixed,Heavy.ids,Minima.fee,heavy]
  apply TermBound.fourth
  · term_count
  · decide
  decide

theorem Legal.heavyTime : TermBound (e.a.k+Y) (Heavy.price e.scale) 200 1 := by
  have t := enlarged (Nat.le_trans a.size (Nat.le_add_left Y e.a.k))
  have l := enlarged (Nat.le_trans (Nat.div_le_self e.scale.macroWidth e.scale.span)
    (Nat.le_trans a.size (Nat.le_add_left Y e.a.k)))
  unfold Heavy.price
  have h := TermBound.sum (TermBound.sum
    (TermBound.number (k:=e.a.k+Y) (by decide : 40 ≤ 1024))
    (TermBound.prod (TermBound.number (by decide : 128 ≤ 1024)) (TermBound.scalar t)))
    (TermBound.prod (TermBound.number (by decide : 32 ≤ 1024)) (TermBound.scalar l))
  exact h

theorem Legal.directFee (y : Targets X) :
    (direct c i y (e.rows i) (e.columns i)).work ≤ 1024 * Growth.base (e.a.k+Y)^4 := by
  obtain ⟨u,v,x,_⟩ := a.costs i
  apply Nat.le_trans (Nat.add_le_add_right (min_cost c i (e.rows i) (e.columns i)) 8)
  unfold Minima.fee
  apply TermBound.fourth
  · term_count
  · decide
  decide

theorem Legal.classTime :
    (e.classify i).work ≤ (N*(2*e.a.k+7))+1024 * Growth.base (e.a.k+Y)^4 := by
  apply Nat.le_trans (classify_cost (a.left.ok i) e.I e.D (a.limits i).1)
  obtain ⟨u,v,_,_⟩ := a.costs i
  have k := enlarged (Nat.le_add_right e.a.k Y)
  unfold classCost Buckets.fee
  rw [Nat.add_comm 4 (N*_)]
  simp only [Nat.add_assoc]
  apply Nat.add_le_add_left
  apply TermBound.fourth
  · term_count
  · decide
  decide

theorem Legal.sortTime :
    (Sort.order (c.precedes i e.a.roots e.a.k) e.I.list).work ≤
      2+Growth.base e.a.k^24*N := by
  have t := (c.sort_spec i a.data.st e.I.list).2.2
  rw [e.I.length] at t
  apply Nat.le_trans t
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_right
  have u : b < 2^e.a.k := by
    have := c.pos;have := c.size;have := a.data.st.room;omega
  have := logs u
  have := logs a.rows
  simp only [sortRate,Sort.budget,compareCost,Envelope.OrderKey.fee,
    Strings.compareFee,Strings.ropeFee]
  apply raise
  · scalar_count
  decide

end Diameter.Cuts.Frame.Scene
