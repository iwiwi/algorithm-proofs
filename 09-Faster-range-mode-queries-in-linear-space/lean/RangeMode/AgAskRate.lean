module

public import RangeMode.AgAsk

@[expose] public section

namespace RangeMode.AG
open RAM Machine

theorem within_mono {k n : Nat} {p : Program} {w t : Nat} {s : State}
    (h : Within k p w s t) (he : k≤n) : Within n p w s t := by
  intro j hj i hi
  have hh := h j hj i hi
  cases i <;> first | exact trivial | exact Nat.lt_of_lt_of_le hh he

def queryBudget (C : Nat) :=
  C+1+(C+1)^2*Band.coeff Bulk.standard 1+(Band.Params.bill Bulk.standard+682000000000)

theorem firstBudget (C : Nat) : C+1≤queryBudget C :=
  Nat.le_trans (Nat.le_add_right ..) (Nat.le_add_right ..)

theorem secondBudget (C : Nat) :
    (C+1)^2*Band.coeff Bulk.standard 1≤queryBudget C :=
  Nat.le_trans (Nat.le_add_left ..) (Nat.le_add_right ..)

theorem thirdBudget (C : Nat) :
    Band.Params.bill Bulk.standard+682000000000≤queryBudget C := Nat.le_add_left ..

theorem rate_le {C D n B t : Nat}
    (ht : t≤(C+1)*B) (hd : queryBudget C ≤ D)
    (hp : B^2*(n.log2+1)^4 ≤ Band.coeff Bulk.standard 1*n*((n.log2+1).log2+1)) :
    Rate D n t := by
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ht 2))
  rw [Nat.mul_pow,Nat.mul_assoc]
  apply Nat.le_trans (Nat.mul_le_mul_left _ hp)
  rw [← Nat.mul_assoc,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_trans (secondBudget _) hd))

structure Installed (A : List Nat) (a : Band.Params) (pre : State) : Prop where
  valid : Valid (Concrete.width A.length) pre
  length : pre.reg 0=kept A.length
  index : StoredIndex A a pre.mem

variable {A : List Nat} {a : Band.Params} {c : Bulk.Core} {pre : State}
  {l z C D : Nat} {b : Block}

theorem Installed.memory (h : Installed A a pre) (hs : Fine.Linked c A.length a) :
    StoredIndex A a (retained pre (pre.reg 0)) :=
  h.index.preserve hs (fun i hi => by rw [retained,h.length,ite_eq_left hi])

theorem Installed.pad (h : Installed A a pre) (i : Nat) (hi : kept A.length≤i) :
    retained pre (pre.reg 0) i=0 := by rw [retained,h.length,ite_eq_right (Nat.not_lt.mpr hi)]

theorem Installed.start (h : Installed A a pre) (hs : Fine.Linked c A.length a)
    (hl : l<z) (hz : z≤A.length) :
    Valid (Concrete.width A.length) (startQuery pre A.length l z) := by
  apply init_valid
  · have hp := Concrete.cap_fits hs.clock.pos
    have ht := h.valid.1 0
    intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    unfold Concrete.cap at hp; omega
  intro i
  unfold retained
  split
  · exact h.valid.2 _
  exact Nat.pow_pos (by decide)

end RangeMode.AG
