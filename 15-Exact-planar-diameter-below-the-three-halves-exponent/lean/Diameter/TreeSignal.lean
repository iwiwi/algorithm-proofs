module

public import Diameter.TreePrefix

@[expose] public section

namespace Diameter.Polygon

open Planar.QCircuit

variable {V D : Type} {A : Layout V D} {t : A.Tree}
  {col : V → Tint} {x y : V} {i j h fee : Nat}

structure Ancestors (V : Type) where
  level : V → Meter Nat
  find : V → Nat → Meter V

structure Indexed (t : A.Tree) (q : Ancestors V) (h fee : Nat) : Prop where
  limit : ∀ x, t.depth x+1 < 2^h
  level : ∀ x, (q.level x).out = t.depth x ∧ (q.level x).work ≤ fee
  find : ∀ x i, i ≤ t.depth x →
    t.Under (q.find x i).out x ∧ t.depth (q.find x i).out = i ∧ (q.find x i).work ≤ fee

def mark (q : Ancestors V) (color : V → Meter Tint) (x : V) (i : Nat) : Meter Tint :=
  (q.find x i).next color

def same (q : Ancestors V) (color : V → Meter Tint) (x : V) (i : Nat) : Meter Bool :=
  let y := mark q color x i
  ⟨decide (y.out = .a), y.work+1⟩

def integrate (q : Ancestors V) (color : V → Meter Tint) (x : V) : Meter Int :=
  let n := q.level x
  let u := bisect (same q color x) 0 (n.out+1)
  if n.out < u.out then ⟨0,n.work+u.work+1⟩ else
    let z := mark q color x u.out
    ⟨token z.out,n.work+u.work+z.work+1⟩

def liveSignal (q : Ancestors V) (color : V → Meter Tint) (u v : V) : Meter Bool :=
  let a := color u
  let b := color v
  let p := integrate q color u
  let r := integrate q color v
  ⟨decide (Tint.jump a.out b.out + (p.out-r.out) ≠ 0), a.work+b.work+p.work+r.work+1⟩

def signalCost (h fee : Nat) := 2*((2*fee+3)*h+3*fee+3)+2*fee+1

variable [DecidableEq V] {q : Ancestors V} {color : V → Meter Tint}

theorem integrate_spec (init : Initial t col) (idx : Indexed t q h fee)
    (serve : ∀ v, (color v).out = col v ∧ (color v).work ≤ fee) (x : V) :
    (integrate q color x).out = treeSum t (signal A col) x ∧
    (integrate q color x).work ≤ (2*fee+3)*h+3*fee+3 := by
  obtain ⟨r,lo,hi,pred,nil,bill⟩ := cutoff init x
  obtain ⟨len,cost⟩ := idx.level x
  have test (i) (_ : 0 ≤ i) (bound : i < 0+(t.depth x+1)) :
      ((same q color x i).out = true ↔ i < r) ∧ (same q color x i).work ≤ 2*fee+2 := by
    obtain ⟨hx,eq,w⟩ := idx.find x i (by omega)
    obtain ⟨e,s⟩ := serve (q.find x i).out
    simp only [same,mark,Meter.next_out,Meter.next_work,e,decide_eq_true_eq,pred _ hx,eq]
    exact ⟨trivial,by omega⟩
  obtain ⟨eq,size⟩ := bisect_spec (idx.limit x) (Nat.zero_le r) (by omega) test
  rw [show 2*fee+2+1 = 2*fee+3 by omega] at size
  simp only [integrate,len,eq]
  split
  · rename_i no
    exact ⟨(nil (by omega)).symm,by simp only; omega⟩
  rename_i found
  obtain ⟨hx,atR,w⟩ := idx.find x r (by omega)
  obtain ⟨e,s⟩ := serve (q.find x r).out
  simp only [mark,Meter.next_out,Meter.next_work,e]
  exact ⟨(bill _ hx atR).symm,by omega⟩

theorem liveSignal_spec (init : Initial t col) (idx : Indexed t q h fee)
    (serve : ∀ v, (color v).out = col v ∧ (color v).work ≤ fee) (d : D) :
    ((liveSignal q color (A.vertex d) (A.End d)).out = true ↔
      residual A (treeSum t (signal A col)) (signal A col) d ≠ 0) ∧
    (liveSignal q color (A.vertex d) (A.End d)).work ≤ signalCost h fee := by
  obtain ⟨lx,wx⟩ := integrate_spec init idx serve (A.vertex d)
  obtain ⟨ly,wy⟩ := integrate_spec init idx serve (A.End d)
  obtain ⟨x,cx⟩ := serve (A.vertex d)
  obtain ⟨y,cy⟩ := serve (A.End d)
  simp only [liveSignal,x,y,lx,ly,decide_eq_true_eq,signalCost]
  exact ⟨by rfl,by omega⟩

end Diameter.Polygon
