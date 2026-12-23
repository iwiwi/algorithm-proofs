module

public import Diameter.RowUpdates

@[expose] public section

namespace Diameter.RowPlan

open Planar.QCircuit Planar.Credit Cycles Probe Rope

variable {V : Type} {n k b M N : Nat}

structure Data (V : Type) where
  fromNode : V → Option V
  update : V → List Edit

def previous (a : Data V) (f : V → Fin b → Int) (x : V) (i : Fin b) :=
  match a.fromNode x with
  | none => 0
  | some y => f y i

structure Valid (a : Data V) (order : List V) (f : V → Fin b → Int)
    (dist : V → Int) (M N : Nat) : Prop where
  sorted : order.Pairwise (fun x y => dist x ≤ dist y)
  nodup : order.Nodup
  pred : ∀ x y, a.fromNode x = some y → dist y < dist x
  small : ∀ x i, (f x i).natAbs ≤ M
  fits : ∀ x, Fits b M (a.update x)
  changes : ∀ x i, f x i = previous a f x i + amount (a.update x) i.val
  size : total (fun x => (a.update x).length) order ≤ N

variable {I : Index V n} {a : Data V} {order : List V} {dist : V → Int}
  {f : V → Fin b → Int}

def Closed (a : Data V) (xs : List V) :=
  ∀ x ∈ xs, ∀ y, a.fromNode x = some y → y ∈ xs

structure State (_V : Type) where
  book : Book
  zero : Rope
  tab : Trie Rope

def read (I : Index V n) (s : State V) (x : V) := (s.tab.key (code I x)).out

def source (I : Index V n) (s : State V) (a : Data V) (x : V) : Meter Rope :=
  match a.fromNode x with
  | none => ⟨s.zero,1⟩
  | some y => (s.tab.key (code I y)).add 1

def cap (k N : Nat) := capacity k (2*N)

def maxValue (M N : Nat) := M+M*(2*N)

def baseFee (k M N : Nat) := 1+(joinCost (cap k N) (maxValue M N)+1)*k+3

def stepFee (k : Nat) := 2*k+14

def perEdit (k M N : Nat) := (Probe.rate (cap k N) (maxValue M N) k)*2+5

def count (a : Data V) (xs : List V) := total (fun x => (a.update x).length) xs

structure Stable (I : Index V n) (s : State V) (f : V → Fin b → Int)
    (k : Nat) (a : Data V) (xs : List V) : Prop where
  sound : s.book.Sound
  empty : Ok s.book k s.zero
  zeros : ∀ i, s.zero.val 0 k i = 0
  ok : ∀ x ∈ xs, Ok s.book k (read I s x)
  eq : ∀ x ∈ xs, ∀ i, i < 2^k → (read I s x).val 0 k i = doubled b (f x) i
  size : s.book.size ≤ cap k (count a xs)

theorem previous_val {x : V} {s : State V}
    (st : Stable I s f k a order)
    (present : ∀ y, a.fromNode x = some y → y ∈ order)
    (lim : n ≤ 2^k) :
    let z := source I s a x
    Ok s.book k z.out ∧ (∀ i, i < 2^k → z.out.val 0 k i = doubled b (previous a f x) i) ∧
      z.work ≤ k+2 := by
  cases h : a.fromNode x with
  | none =>
    refine ⟨by rw [source,h];exact st.empty,?_,by simp [source,h]⟩
    intro i _
    simp [source,h,st.zeros,previous,doubled]
  | some y =>
    rw [source,h]
    refine ⟨st.ok y (present y h),?_,?_⟩
    · intro i lt
      rw [show previous a f x = f y by funext j;simp [previous,h]]
      exact st.eq y (present y h) i lt
    have := s.tab.key_cost ((codes I lim).size y)
    rw [Meter.add_work];omega

theorem apply_spec {xs : List V} (valid : Valid a order f dist M N) (x : V)
    (k : Nat) {s : State V} (st : Stable I s f k a xs)
    (present : ∀ y, a.fromNode x = some y → y ∈ xs)
    (lim : n ≤ 2^k) (room : count a (x::xs) ≤ N) :
    let r := (source I s a x).out
    let z := applyEdits k s.book r (duplicate b (a.update x))
    Version s.book k z.out ∧ z.out.1.size ≤ cap k (count a (x::xs)) ∧
    (∀ i, i < 2^k → z.out.2.val 0 k i = doubled b (f x) i) ∧
    z.work ≤ 3+Probe.rate (cap k N) (maxValue M N) k*2*(a.update x).length := by
  obtain ⟨ok,eq,_⟩ := previous_val st present lim
  let r := (source I s a x).out
  have short : ∀ i, i < 2^k → (r.val 0 k i).natAbs ≤ M := by
    intro i lt
    unfold r; rw [eq i lt]
    have pr (j : Fin b) : (previous a f x j).natAbs ≤ M := by
      unfold previous
      split
      · simp
      exact valid.small _ _
    unfold doubled
    split
    · exact pr _
    split
    · exact pr _
    simp
  have len : count a (x::xs) = (a.update x).length + count a xs := rfl
  let ed := duplicate b (a.update x)
  have twice : ed.length = 2*(a.update x).length := duplicate_length ..
  have many : ed.length ≤ 2*N := by rw [len] at room;omega
  have bound : s.book.size+(1+4*k)*ed.length ≤ cap k (count a (x::xs)) := by
    have z := st.size
    rw [twice,len]
    unfold cap capacity at z ⊢
    rw [Nat.mul_add,Nat.mul_add];omega
  have top := Nat.add_le_add_left (Nat.mul_le_mul_left (1+4*k)
    (Nat.mul_le_mul_left 2 room)) k
  obtain ⟨work,size,val,bill⟩ := applied st.sound ok (M:=maxValue M N) short
    (Nat.le_trans bound top) (Nat.add_le_add_left (Nat.mul_le_mul_left M many) M)
    (duplicate_fits (valid.fits x))
  refine ⟨work,Nat.le_trans size bound,?_,by rw [twice,←Nat.mul_assoc] at bill;exact bill⟩
  intro i lt
  rw [val i lt,eq i lt,duplicate_amount (valid.fits x)]
  unfold doubled
  split
  · exact (valid.changes x _).symm
  split
  · exact (valid.changes x _).symm
  rfl

end Diameter.RowPlan
