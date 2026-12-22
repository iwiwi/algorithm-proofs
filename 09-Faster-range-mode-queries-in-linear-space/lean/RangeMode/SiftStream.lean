module

public import RangeMode.SiftScan

@[expose] public section

namespace RangeMode.Sift
open Probe Packed Thin Digits Deep Fringe Ladder

abbrev Stream := Nat → List Nat

def Fits (p : Format) (n : Nat) (S : Mask) (w : Stream) :=
  ∀ i < n, p.Valid (row p.n S i) (w i)
def amount (n : Nat) (w : Stream) := total n (fun i => (w i).length)
def used (n : Nat) (w : Stream) := 2*n+amount n w

theorem size_bound {p : Format} {n : Nat} {S : Mask} {w : Stream} (h : Fits p n S w) :
    used n w * p.a ≤ 3*n*p.a+weight (n*p.n) S := by
  have ht : amount n w*p.a ≤ weight (n*p.n) S + n*p.a := by
    rw [amount,Nat.mul_comm,← total_scale,← row_sum]
    apply Nat.le_trans _ (Nat.le_of_eq ((total_add n (fun i => (row p.n S i).length)
      (fun _ => p.a)).trans (by rw [total_const])))
    apply total_le; intro i hi
    rw [Nat.mul_comm]
    exact (h i hi).2.2
  rw [used,Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc 3]; omega

theorem double (n : Nat) (f : Vec) :
    total n (fun g => f (2*g) + f (2*g+1)) = total (2*n) f := by
  induction n with
  | zero => rfl
  | succ n ih => rw [total,ih,Nat.mul_succ,total,total,Nat.add_assoc]

namespace Pass

def advance (z : Pass) (n : Nat) (m l r : Mem) (w : Stream) : Work Stream :=
  let f := z.both m l r w
  ⟨fun g => (f g).val,128+total n (fun g => (f g).time)⟩

theorem advance_time (z : Pass) (n : Nat) (m l r : Mem) (w : Stream) :
    (z.advance n m l r w).time ≤ 128+256*used (2*n) w := by
  simp only [advance,both_time,total_add,total_const,total_scale]
  rw [← total_add,double (f := fun i => (w i).length)]
  unfold used amount; omega

theorem advance_ok {z : Pass} {n : Nat} {x y : Vec} {S : Mask} {m l r : Mem} {w : Stream}
    (h : z.Ready (2*n) x y m l r) (hw : Fits z.p (2*n) S w) :
    Fits z.q n (fun i => S i && check x y i) (z.advance n m l r w).val :=
  fun _ hi => both_ok h hi hw

end Pass

def initial (p : Format) (S : Mask) : Stream := fun g =>
  let xs := row p.n S g
  p.split xs.length xs

theorem initial_ok (p : Format) (n : Nat) (S : Mask) : Fits p n S (initial p S) :=
  fun _ _ => Format.split_ok (row_range _ _ _) (Nat.le_refl _)

def width (w : Stream) := fun i => 1+(w i).length
def write (n : Nat) (w : Stream) :=
  assemble n (width w) (fun i => Packed.Plan.record (w i))
def readRow (m : Mem) := (List.range (m 0).toNat).map (fun j => (m (1+j)).toNat)
def read (n : Nat) (m : Mem) : Work Stream :=
  let f := atIndex n m
  ⟨fun i => readRow (f i),64*(n+total n (fun i => (f i 0).toNat))⟩

theorem storage_eq (n : Nat) (w : Stream) : storage n (width w) = used n w := by
  unfold storage width used amount
  rw [total_add,total_const,Nat.mul_one]; omega

theorem read_ok {n : Nat} {w : Stream} {m : Mem}
    (hm : Agrees (used n w) m (write n w)) :
    let out := read n m
    (∀ i < n, out.val i = w i) ∧ out.time ≤ 64*used n w := by
  rw [← storage_eq] at hm
  have hx (i : Nat) (hi : i < n) : (atIndex n m i 0).toNat = (w i).length :=
    Packed.Plan.rec_len (index_ok hm hi)
  constructor
  · intro i hi
    dsimp only [read,readRow]
    rw [hx i hi]
    apply List.ext_getElem (by simp)
    intro j _ hj
    rw [List.getElem_map,List.getElem_range]
    exact Packed.Plan.rec_elem (index_ok hm hi) (Nat.le_refl _) hj
  · dsimp only [read,used,amount]
    rw [total_congr hx]; omega

end RangeMode.Sift
