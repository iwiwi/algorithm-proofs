module

public import Diameter.SourceIndex

@[expose] public section

namespace Diameter.Multiple

open Planar.QCircuit PathOrder Climb Meter

variable {V D F : Type} {A : Layout V D} {face : D → F}
  {w : D → Int} {order ord : D → Nat} {P : Paths A w order} {I : Instance V D}
  {n h f m l r i j k b : Nat} {L : A.Listing face m} {K : V → Nat}
  {T : Table V D}

structure Interval (P : Paths A w order) (L : A.Listing face m) (k : Nat)
    (I : Instance V D) (l r : Nat) : Prop where
  le : l ≤ r
  top : r < m
  inject : ∀ i j, i < j → j < m → L.point i ≠ L.point j
  room : I.arcs.length < 2^k
  simple : Simple (A:=A) I
  same : ∀ i, l ≤ i → i ≤ r → Preserves P (L.point i) I

theorem Interval.first (p : Interval P L k I l r) :
    Preserves P (L.point l) I := p.same _ (Nat.le_refl _) p.le

theorem Interval.both (p : Interval P L k I l r) (lt : l < r) :
    Slice P I L l r := ⟨lt,p.top,p.inject l r lt p.top,p.simple,p.same⟩

theorem Recorded.perm {xs ys : List V} (ok : Recorded P L l r K T xs) (e : xs.Perm ys) :
    Recorded P L l r K T ys :=
  ⟨fun _ m => ok.stored _ (e.mem_iff.mpr m),
    fun _ m => ok.empty _ (fun h => m (e.mem_iff.mp h))⟩

def fee (k : Nat) := 2*searchFee k + (8*k+58)

structure Step (V D : Type) where
  table : Table V D
  rows : Rows V D
  next : Instance V D

variable [DecidableEq D]

theorem descend (S : A.Sphere face n h f) (ω : Numbered A ord)
    (p : Interval P L k I l r) (lt : l < r) (ok : Recorded P L l r K T I.nodes)
    (a : l ≤ i) (b : i ≤ j) (c : j ≤ r) :
    Interval P L k (reduce K ord I T).out i j := by
  refine ⟨b,Nat.lt_of_le_of_lt c p.top,p.inject,?_,p.simple.reduce _ _ _,
    fun d u v => surviving (p.both lt) S ω ok (by omega) (by omega)⟩
  exact Nat.lt_of_le_of_lt (gather_len _ _) p.room

variable [Inhabited V] [Inhabited D]

def pass (K : V → Nat) (order ord : D → Nat) (source : Nat → V)
    (k l r : Nat) (I : Instance V D) : Meter (Step V D) :=
  let a := endpoint K order I (source l) k
  let b := endpoint K order I (source r) k
  let t := freeze K ord a.out.parents b.out.parents a.out.list
  let rows := frozen K t.out I.nodes
  let next := reduce K ord I t.out
  ⟨⟨t.out,rows.out,next.out⟩,a.work+b.work+t.work+rows.work+next.work+6⟩

theorem pass_spec (S : A.Sphere face n h f) (ω : Numbered A ord) (key : Keys K k)
    (p : Interval P L k I l r) (lt : l < r) :
    let z := pass K order ord L.point k l r I
    Recorded P L l r K z.out.table I.nodes ∧
    z.out.rows.length ≤ I.arcs.length ∧
    z.work+2*z.out.rows.length+6 ≤ fee k*(I.arcs.length+1) := by
  have q := p.both lt
  obtain ⟨a,c⟩ := endpoint_spec key p.simple q.low p.room
  obtain ⟨b,d⟩ := endpoint_spec key p.simple q.high p.room
  obtain ⟨ok,w⟩ := freeze_spec q S ω key a.parents b.parents a.down
  rw [a.perm.length_eq] at w
  have correct := ok.perm a.perm
  let t := (pass K order ord L.point k l r I).out.table
  have u := frozen_cost key t I.nodes
  have f := reduce_cost key ord I t
  have small := p.simple.size p.first
  have len := Nat.le_trans (gather_len (done K t) I.nodes) small
  refine ⟨correct,len,?_⟩
  have bill : I.nodes.length*(4*k+14)+I.nodes.length*(k+6)+I.nodes.length*(k+5) ≤
      I.arcs.length*(6*k+25) := by
    rw [←Nat.mul_add,←Nat.mul_add,show 4*k+14+(k+6)+(k+5) = 6*k+25 by omega]
    exact Nat.mul_le_mul_right _ small
  have add : I.arcs.length*(6*k+25)+I.arcs.length*(2*k+10) =
      I.arcs.length*(8*k+35) := by
    rw [← Nat.mul_add,show 6*k+25+(2*k+10) = 8*k+35 by omega]
  have result : fee k * (I.arcs.length+1) =
      2*(searchFee k*(I.arcs.length+1))+I.arcs.length*(8*k+35)+23*I.arcs.length+(8*k+58) := by
    rw [fee,Nat.add_mul,Nat.mul_assoc 2,Nat.mul_succ (8*k+58),
      show 8*k+58 = 8*k+35+23 by omega,Nat.add_mul (8*k+35),Nat.mul_comm (8*k+35)]
    omega
  rw [result]
  dsimp only [t,pass,frozen] at u f len ⊢
  omega

def finish (K : V → Nat) (order : D → Nat) (source : Nat → V)
    (k l : Nat) (I : Instance V D) :=
  (endpoint K order I (source l) k).next (leaf I l)

omit [DecidableEq D] in
theorem finish_spec (key : Keys K k) (p : Interval P L k I l l) (b : Nat) :
    let z := finish K order L.point k l I
    Right P L I l l k b z.out ∧ z.out.changes.length ≤ I.arcs.length ∧
    z.work+1 ≤ fee k*(I.arcs.length+1) := by
  obtain ⟨a,c⟩ := endpoint_spec key p.simple p.first p.room
  obtain ⟨good,f,rows⟩ := leaf_spec a b
  have small := p.simple.size p.first
  have bill := Nat.mul_le_mul (show k+8 ≤ 8*k+58 by omega) (show I.nodes.length ≤ I.arcs.length+1 by omega)
  rw [Nat.mul_comm (k+8)] at bill
  refine ⟨good,by rw [finish,Meter.next_out,rows]; exact small,?_⟩
  rw [finish,Meter.next_work,fee,Nat.add_mul,Nat.mul_assoc 2]
  have reserve : 8 ≤ searchFee k*(I.arcs.length+1) :=
    Nat.le_trans (show 8 ≤ searchFee k by unfold searchFee; omega)
      (Nat.le_mul_of_pos_right _ (by omega))
  omega

end Diameter.Multiple
