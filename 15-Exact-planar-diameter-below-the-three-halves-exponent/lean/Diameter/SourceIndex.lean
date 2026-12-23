module

public import Diameter.ParentRows

@[expose] public section

namespace Diameter.Multiple

open Planar.QCircuit Climb TimeLine

structure Index (V D : Type) where
  changes : Events V D
  query : Nat → V → Meter Int

variable {V D F : Type} {A : Layout V D} {face : D → F}
  {w : D → Int} {order ord : D → Nat} {P : Paths A w order} {I : Instance V D}
  {n h f m l r i j k b : Nat} {L : A.Listing face m} {K : V → Nat}
  {T : Table V D} {x : V} {d : D} {a c : Index V D}

def queryFee (k b : Nat) := 2*k+6+b*(k+6)

structure Right (P : Paths A w order) (L : A.Listing face m) (I : Instance V D)
    (l r k b : Nat) (a : Index V D) : Prop where
  empty : ∀ i, i < l ∨ r < i → now i a.changes = []
  parents : ∀ i, l ≤ i → i ≤ r → RowsMatch P (L.point i) I (now i a.changes)
  length : ∀ i, l ≤ i → i ≤ r → ∀ x ∈ I.nodes,
    (a.query i x).out = P.dist (L.point i) x ∧ (a.query i x).work ≤ queryFee k b

def leaf (I : Instance V D) (l : Nat) (z : Result V D) : Meter (Index V D) :=
  let xs := singleRows z.parents I.nodes
  ⟨⟨emit l l xs.out,fun _ x =>
    let y := z.prices x
    ⟨y.out.getD 0,y.work+1⟩⟩,xs.work+xs.out.length+3⟩

theorem leaf_spec {z : Result V D} (ok : Endpoint P I k (L.point l) z) (b : Nat) :
    Right P L I l l k b (leaf I l z).out ∧
    (leaf I l z).work ≤ 4+I.nodes.length*(k+8) ∧
    (leaf I l z).out.changes.length = I.nodes.length := by
  obtain ⟨rows,cost⟩ := singleRows_spec ok.parents
  have len := rows.1.length_eq
  rw [List.length_map] at len
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
  · intro i no
    dsimp only [leaf]
    rw [emit_now,ite_eq_right (by omega)]
  · intro i u v
    dsimp only [leaf]
    rw [show i = l by omega,emit_now,ite_eq_left (by omega)]
    exact rows
  · intro i u v x m
    have := ok.price.time x
    dsimp only [leaf]
    rw [show i = l by omega,ok.price.defined _ (.inr m)]
    exact ⟨rfl,by unfold queryFee; omega⟩
  · dsimp only [leaf]
    rw [Nat.mul_succ I.nodes.length]
    omega
  exact (List.length_map ..).trans len

def lift (K : V → Nat) (T : Table V D) (a : Index V D) (i : Nat) (x : V) : Meter Int :=
  let p := see K T x
  let target := match p.out.bind Slot.stem with
    | none => (x,(0:Int))
    | some z => (z.tail,z.cost)
  let value := a.query i target.1
  ⟨value.out+target.2,p.work+value.work+4⟩

def join (K : V → Nat) (T : Table V D) (l j r : Nat) (xs : Rows V D)
    (a c : Index V D) : Meter (Index V D) :=
  ⟨⟨emit l r xs ++ (a.changes ++ c.changes),
    fun i x => (lift K T (if i ≤ j then a else c) i x).add 1⟩,
    2*xs.length+a.changes.length+3⟩

variable [DecidableEq D]

theorem lift_spec (key : Keys K k) (ok : Recorded P L l r K T I.nodes)
    (lo : l ≤ i) (hi : i ≤ r) (m : x ∈ I.nodes)
    (sub : ∀ y ∈ (reduce K ord I T).out.nodes,
      (a.query i y).out = P.dist (L.point i) y ∧ (a.query i y).work ≤ queryFee k b) :
    (lift K T a i x).out = P.dist (L.point i) x ∧
      (lift K T a i x).work+1 ≤ queryFee k (b+1) := by
  have price : (see K T x).work ≤ k+1 := T.key_cost (key.size x)
  obtain ⟨p,h,u,v⟩ := ok.stored x m
  have increase : queryFee k (b+1) = queryFee k b + (k+6) := by
    unfold queryFee
    rw [Nat.succ_mul b, ← Nat.add_assoc]
  dsimp only [lift]
  rw [h,Option.bind_some,increase]
  split
  next eq =>
    obtain ⟨t,c⟩ := sub _ (access ok ⟨p,h,eq⟩)
    exact ⟨by simpa using t,by dsimp only; omega⟩
  next z eq =>
    obtain ⟨t,c⟩ := sub z.tail (access ok (v z eq))
    have f := u.chosen z eq i lo hi
    exact ⟨by dsimp only; rw [t,f.tight],by dsimp only; omega⟩

theorem join_spec (S : A.Sphere face n h f) (q : Slice P I L l r)
    (key : Keys K k) (ok : Recorded P L l r K T I.nodes)
    (lj : l ≤ j) (jr : j < r)
    (left : Right P L (reduce K ord I T).out l j k b a)
    (right : Right P L (reduce K ord I T).out (j+1) r k b c) :
    Right P L I l r k (b+1) (join K T l j r (frozen K T I.nodes).out a c).out := by
  constructor
  · intro i no
    dsimp only [join]
    rw [now_append,now_append,emit_now,ite_eq_right (by omega),
      left.empty i (by omega),right.empty i (by omega)]
    rfl
  · intro i lo hi
    dsimp only [join]
    rw [now_append,now_append,emit_now,ite_eq_left ⟨lo,hi⟩]
    by_cases e : i ≤ j
    · rw [right.empty i (by omega),List.append_nil]
      exact RowsMatch.extend q S ok lo hi (left.parents i lo e)
    rw [left.empty i (by omega),List.nil_append]
    exact RowsMatch.extend q S ok lo hi (right.parents i (by omega) hi)
  intro i lo hi x u
  simp only [join,Meter.add_out,Meter.add_work,Nat.add_comm 1]
  split
  next e => exact lift_spec key ok lo hi u (left.length i lo e)
  next => exact lift_spec key ok lo hi u (right.length i (by omega) hi)

end Diameter.Multiple
