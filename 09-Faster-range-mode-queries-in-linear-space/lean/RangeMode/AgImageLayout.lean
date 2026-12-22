module

public import RangeMode.AgRelocate
public import RangeMode.AgTarget

@[expose] public section

namespace RangeMode.AG
open RAM Machine

/-- A fixed offset lets preparation and querying use the same addresses
even for data-dependent layer volumes. -/
def kept (n : Nat) := 16384*n
def imageBase (n : Nat) := Concrete.cap n+5

structure StoredIndex (A : List Nat) (a : Band.Params) (m : Tape) : Prop where
  book : Fine.Book A a.B a.Q m
  q : m (Concrete.cap A.length+0)=a.q
  b : m (Concrete.cap A.length+1)=a.b
  r : m (Concrete.cap A.length+2)=a.r
  v : m (Concrete.cap A.length+3)=a.v
  size : m (Concrete.cap A.length+4)=(Fine.data a.board A).size
  copy : agrees (Fine.data a.board A) m (imageBase A.length)

def queryArena (n : Nat) (a : Band.Params) : Arena :=
  ⟨Concrete.width n,kept n,kept n+querySpace a⟩

variable {A : List Nat} {a : Band.Params} {c : Bulk.Core} {m v : Tape} {n : Nat}

theorem fitsImage (h : Fine.Linked c A.length a) :
    imageBase A.length+2*(Fine.data a.board A).size≤kept A.length := by
  have := Fine.extent h; have := h.clock.pos
  unfold imageBase kept Concrete.cap; omega

theorem link_small (h : Fine.Linked c n a) : n<a.N := by
  rw [Band.Params.N,h.schedule.top]; exact Nat.lt_log2_self

theorem arena_small (h : Fine.Linked c n a) :
    kept n+querySpace a < 2^Concrete.width n := by
  rw [word h]
  have hn : 2^13≤a.N := Nat.pow_le_pow_right (by decide) (large a)
  have hN : a.N≤a.N^5 := by
    simpa using Nat.pow_le_pow_right (show 0<a.N by omega) (by decide : 1≤5)
  have hk := link_small h
  have hh := query_small a
  have hc : 16385*a.N^5 ≤ a.N^7 := by
    rw [show 7=2+5 from rfl,Nat.pow_add]
    exact Nat.mul_le_mul_right _ (Nat.le_trans (by decide : 16385≤(2^13)^2)
      (Nat.pow_le_pow_left hn _))
  exact Nat.lt_of_le_of_lt (by unfold kept; omega : kept n+querySpace a≤a.N^7)
    (limbs (by decide))

theorem kept_fits (h : Fine.Linked c n a) : kept n<2^Concrete.width n :=
  Nat.lt_of_le_of_lt (Nat.le_add_right ..) (arena_small h)

theorem StoredIndex.preserve (h : StoredIndex A a m) (hs : Fine.Linked c A.length a)
    (he : EqTo (kept A.length) v m) : StoredIndex A a v := by
  have hi := fitsImage hs
  have hu : ∀ j<5, v (Concrete.cap A.length+j)=m (Concrete.cap A.length+j) :=
    fun j hj => he _ (by unfold imageBase at hi; omega)
  have hk : Machine.Keep (12*A.length) m v := by
    intro i hi
    exact he _ (by unfold kept; omega)
  refine ⟨Fine.retain hs.clock.toShape h.book hk,(hu 0 (by decide)).trans h.q,
    (hu 1 (by decide)).trans h.b,(hu 2 (by decide)).trans h.r,(hu 3 (by decide)).trans h.v,
    (hu 4 (by decide)).trans h.size,?_⟩
  intro j hj
  exact (he _ (by omega)).trans (h.copy _ hj)

end RangeMode.AG
