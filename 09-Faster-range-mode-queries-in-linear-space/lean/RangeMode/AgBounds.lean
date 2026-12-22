module

public import RangeMode.AgRanks

@[expose] public section

namespace RangeMode.AG
open Thin Bulk Rule Digits

theorem child_offset {i n : Nat} (hi : i<n) (d : Nat) : i*d+d≤n*d :=
  Nat.le_trans (Nat.le_of_eq (Nat.succ_mul i d).symm) (Nat.mul_le_mul_right _ hi)

theorem append_label {a s i n : Nat} (ha : a<s) (hi : i<n) : a+s*i < s*n := by
  rw [Nat.add_comm,Nat.mul_comm s i,Nat.mul_comm s n]
  exact pair_lt hi ha

namespace Cursor

structure OK (P : Product) (q : Cursor) : Prop where
  depth : q.t≤P.depth
  budget : q.s≤P.depth
  space : q.off+full P.m P.r P.c q.t q.s≤P.table
  code : q.code<q.stride
  scale : q.stride*count P.m^q.t=count P.m^P.depth
  row : q.i<rows P.m P.r q.t
  col : q.j<cols P.m P.c q.t
  rank : q.rank<leaves q.t q.s

variable {P : Product} {q : Cursor} {a b i j r : Nat}

theorem startOK (hs : P.s≤P.depth) (hi : i<P.n) (hj : j<P.w)
    (hr : r<leaves P.depth P.s) : OK P ((root P i j).putRank r) :=
  ⟨Nat.le_refl _,hs,by simp [root,putRank,Product.table],Nat.zero_lt_one,Nat.one_mul _,hi,hj,hr⟩

theorem full_split (P : Product) (ht : 0<q.t) (hs : 0<q.s) :
    full P.m P.r P.c q.t q.s =
      privateCount P.m*q.pWidth P+Rule.common P.m*q.sWidth P := by
  unfold pWidth sWidth
  cases he : q.t with
  | zero => omega
  | succ t =>
    cases he' : q.s with
    | zero => omega
    | succ s => rfl

theorem OK.offLeft (h : OK P q) (ht : 0<q.t) (hs : 0<q.s) :
    (q.ownChild P).off+full P.m P.r P.c (q.ownChild P).t (q.ownChild P).s≤P.table := by
  have hu := child_offset (own_lt P.m q.i q.j) (q.pWidth P)
  have hw := h.space
  rw [full_split P ht hs] at hw
  change q.off+own P.m q.i q.j*q.pWidth P+q.pWidth P≤_
  omega

theorem OK.offRight (h : OK P q) (ht : 0<q.t) (hs : 0<q.s) (ha : a<2) (hb : b<3) :
    (q.sharedChild P a b).off+
      full P.m P.r P.c (q.sharedChild P a b).t (q.sharedChild P a b).s≤P.table := by
  have hu := child_offset (shared_lt P.m q.i q.j ha hb) (q.sWidth P)
  have hw := h.space
  rw [full_split P ht hs] at hw
  change q.off+privateCount P.m*q.pWidth P+shared P.m q.i q.j a b*q.sWidth P+q.sWidth P≤_
  omega

theorem OK.nextStride (h : OK P q) (ht : 0<q.t) :
    q.stride*count P.m*count P.m^(q.t-1)=count P.m^P.depth := by
  rw [Nat.mul_assoc,←Nat.pow_succ',show (q.t-1).succ=q.t by omega,h.scale]

theorem OK.nextRow (h : OK P q) (ht : 0<q.t) :
    q.i/rowSize P.m<rows P.m P.r (q.t-1) := by
  rw [Nat.div_lt_iff_lt_mul (row_pos _),←rows_step,Nat.sub_add_cancel ht]; exact h.row

theorem OK.nextCol (h : OK P q) (ht : 0<q.t) :
    q.j/colSize P.m<cols P.m P.c (q.t-1) := by
  rw [Nat.div_lt_iff_lt_mul (col_pos _),←cols_step,Nat.sub_add_cancel ht]; exact h.col

theorem OK.own (h : OK P q) (ht : 0<q.t) (hs : 0<q.s) (hr : q.rank<q.pCount) :
    OK P (q.ownChild P) :=
  ⟨Nat.le_trans (Nat.sub_le ..) h.depth,h.budget,h.offLeft ht hs,
    append_label h.code (Nat.lt_of_lt_of_le (own_lt ..) (Nat.le_add_right ..)),h.nextStride ht,
    h.nextRow ht,h.nextCol ht,hr⟩

theorem OK.shared (h : OK P q) (ht : 0<q.t) (hs : 0<q.s) (ha : a<2) (hb : b<3) :
    OK P (q.sharedChild P a b) :=
  ⟨Nat.le_trans (Nat.sub_le ..) h.depth,Nat.le_trans (Nat.sub_le ..) h.budget,h.offRight ht hs ha hb,
    append_label h.code (Nat.add_lt_add_left (shared_lt _ _ _ ha hb) _),h.nextStride ht,
    h.nextRow ht,h.nextCol ht,Nat.mod_lt _ (leaves_pos ..)⟩

end Cursor

namespace Cursor

variable {P : Product} {q : Cursor}

def arm (q : Cursor) := (q.rank-q.pCount)/q.sCount

theorem OK.arm (h : OK P q) (ht : 0<q.t) (hs : 0<q.s) :
    q.arm<6 := by
  have hh := h.rank
  rw [leaf_split ht hs] at hh
  have hp : 0<q.sCount := leaves_pos ..
  rw [Cursor.arm,Nat.div_lt_iff_lt_mul hp]
  omega

theorem arm_lt (ha : q.arm<6) : q.arm/3<2 :=
  (Nat.div_lt_iff_lt_mul (by decide : 0<3)).mpr ha

theorem OK.advance (h : OK P q) : OK P (q.advance P) := by
  unfold Cursor.advance
  split
  · exact h
  rename_i ht
  split
  · exact h
  rename_i hs
  have ht' := Nat.pos_of_ne_zero ht
  have hs' := Nat.pos_of_ne_zero hs
  split
  · exact h.own ht' hs' (by assumption)
  exact h.shared ht' hs' (arm_lt (h.arm ht' hs')) (Nat.mod_lt _ (by decide))

theorem OK.walk (h : OK P q) (n : Nat) : OK P (q.walk P n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih.advance

theorem terminal (q : Cursor) (P : Product) (n : Nat) (h : q.t≤n) :
    (q.walk P n).t=0 ∨ (q.walk P n).s=0 := by
  induction n generalizing q with
  | zero => exact Or.inl (Nat.eq_zero_of_le_zero h)
  | succ n ih =>
    by_cases hh : q.t=0 ∨ q.s=0
    · rw [walk_done q P _ hh]; exact hh
    have ht : q.t≠0 := by omega
    have hs : q.s≠0 := by omega
    rw [walk_head]
    apply ih
    rw [Cursor.advance,ite_eq_right ht,ite_eq_right hs]
    split <;> change q.t-1≤n <;> omega

theorem OK.unit (h : OK P q) (ht : q.t=0) : q.i<P.r ∧ q.j<P.c := by
  have hi := h.row; have hj := h.col
  rw [ht,rows_zero] at hi
  rw [ht,cols_zero] at hj
  exact ⟨hi,hj⟩

theorem OK.stride_le (h : OK P q) : q.stride≤count P.m^P.depth := by
  have hp : 0<count P.m := Nat.lt_of_lt_of_le (Nat.mul_pos (row_pos _) (col_pos _))
    (Nat.le_add_right ..)
  exact Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos hp)) (Nat.le_of_eq h.scale)

theorem OK.off_le (h : OK P q) : q.off≤P.table := Nat.le_trans (Nat.le_add_right ..) h.space

theorem memory (P : Product) (f : Bulk.Factors) (m : Mem) (hs : q.s=0) :
    q.unsigned P f m = m (q.off+pair (cols P.m P.c q.t) q.i q.j) := by
  rw [unsigned,hs,descend]; rfl

theorem factor (P : Product) (f : Bulk.Factors) (m : Mem) (ht : q.t=0) (hs : 0<q.s) :
    q.unsigned P f m = (f q.code q.i q.j).val := by
  rw [unsigned,ht]
  cases he : q.s with
  | zero => omega
  | succ s => rfl

end Cursor

end RangeMode.AG
