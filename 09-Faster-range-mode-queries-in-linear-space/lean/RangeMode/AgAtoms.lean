module

public import RangeMode.AgControl

@[expose] public section

namespace RangeMode.AG
open RAM Machine

namespace Block

def lit (i x : Nat) := single (.const i x)
def mov (i j : Nat) := single (copy i j)
def bin (i : Nat) (op : Op) (j k : Nat) := single (.binary op i j k)
def get (i j : Nat) := single (.load i j)
def set (i j : Nat) := single (.store i j)

end Block

variable {a : Arena} {r m : Tape} {x : Nat}

theorem Goes.lit (i : Nat) (h : x<2^a.w) : Goes a (Block.lit i x) r m (put r i x) m 1 := by
  intro pc p hs _
  have ht : Trace a p ⟨pc,r,m⟩ (exec a.w ⟨pc,r,m⟩ (.const i x)) 1 :=
    .step hs.one trivial (EqTo.refl _ _)
  rw [exec,Nat.mod_eq_of_lt h] at ht
  exact ⟨1,Nat.le_refl _,ht⟩

theorem Goes.mov (i j : Nat) : Goes a (Block.mov i j) r m (put r i (r j)) m 1 := by
  intro pc p hs hv
  have ht : Trace a p ⟨pc,r,m⟩ (exec a.w ⟨pc,r,m⟩ (copy i j)) 1 :=
    .step hs.one trivial (EqTo.refl _ _)
  rw [copy_eq hv] at ht
  exact ⟨1,Nat.le_refl _,ht⟩

theorem Goes.bin (i : Nat) (op : Op) (j k : Nat) :
    Goes a (Block.bin i op j k) r m (put r i (op.apply a.w (r j) (r k))) m 1 := by
  intro pc p hs _
  have ht : Trace a p ⟨pc,r,m⟩ (exec a.w ⟨pc,r,m⟩ (.binary op i j k)) 1 :=
    .step hs.one trivial (EqTo.refl _ _)
  exact ⟨1,Nat.le_refl _,ht⟩

theorem Goes.bin_eq (i : Nat) (op : Op) (j k : Nat)
    (eq : op.apply a.w (r j) (r k)=x) :
    Goes a (Block.bin i op j k) r m (put r i x) m 1 :=
  eq ▸ (Goes.bin i op j k)

theorem Goes.get (i : Nat) {j : Nat} (h : r j < a.hi) :
    Goes a (Block.get i j) r m (put r i (m (r j))) m 1 := by
  intro pc p hs _
  have ht : Trace a p ⟨pc,r,m⟩ (exec a.w ⟨pc,r,m⟩ (.load i j)) 1 :=
    .step hs.one h (EqTo.refl _ _)
  exact ⟨1,Nat.le_refl _,ht⟩

theorem Goes.set {i : Nat} (j : Nat) (h : r i < a.hi) (l : a.lo≤r i) :
    Goes a (Block.set i j) r m r (put m (r i) (r j)) 1 := by
  intro pc p hs _
  have ht : Trace a p ⟨pc,r,m⟩ (exec a.w ⟨pc,r,m⟩ (.store i j)) 1 :=
    .step hs.one h (EqTo.after l _ _)
  exact ⟨1,Nat.le_refl _,ht⟩

end RangeMode.AG
