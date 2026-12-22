module

public import RangeMode.AgLabelsTree

@[expose] public section

namespace RangeMode.AG
open Thin Bulk Rule

variable {I J : Type} {e : Env I} {g : Env J} {f : J → I}
  {a : I → Band.Params} {q : I → Cursor} {l : I → Nat}

structure Focus (e : Env I) (a : I → Band.Params) (l : I → Nat) (q : I → Cursor) : Prop where
  guide : Guide e a l
  regs : Snap e q
  legal : ∀ i, Cursor.OK (a i).H (q i)

theorem Focus.pull (h : Focus e a l q) (hf : Refines e g f) :
    Focus g (fun i => a (f i)) (fun i => l (f i)) (fun i => q (f i)) :=
  ⟨h.guide.pull hf,h.regs.pull hf,fun _ => h.legal _⟩

theorem Focus.down (h : Focus e a l q) : Know e (fun i => (q i).t-1) :=
  h.regs.t.sub h.guide.clock.room.one

theorem Focus.reduce (h : Focus e a l q) : Know e (fun i => (q i).s-1) :=
  h.regs.s.sub h.guide.clock.room.one

theorem Focus.depth (h : Focus e a l q) (i : I) : (q i).t<order (a i) :=
  Nat.lt_succ_of_le (h.legal i).depth

theorem Focus.bottom (h : Focus e a l q) (i : I) : (q i).t-1<order (a i) :=
  Nat.lt_of_le_of_lt (Nat.sub_le ..) (h.depth i)

theorem Focus.amount (h : Focus e a l q) (i : I) : (q i).s<order (a i) :=
  Nat.lt_succ_of_le (h.legal i).budget

theorem Focus.spent (h : Focus e a l q) (i : I) : (q i).s-1<order (a i) :=
  Nat.lt_of_le_of_lt (Nat.sub_le ..) (h.amount i)

theorem Focus.pWidth (h : Focus e a l q) :
    Eval e (fun i => (q i).pWidth (a i).H) (fun i => costSquare (a i)) :=
  h.guide.nodes h.down h.regs.s h.bottom h.amount

theorem Focus.sWidth (h : Focus e a l q) :
    Eval e (fun i => (q i).sWidth (a i).H) (fun i => costSquare (a i)) :=
  h.guide.nodes h.down h.reduce h.bottom h.spent

theorem Focus.pCount (h : Focus e a l q) :
    Eval e (fun i => (q i).pCount) (fun i => costSquare (a i)) :=
  h.guide.count h.down h.regs.s h.bottom h.amount

theorem Focus.sCount (h : Focus e a l q) :
    Eval e (fun i => (q i).sCount) (fun i => costSquare (a i)) :=
  h.guide.count h.down h.reduce h.bottom h.spent

theorem Cursor.OK.offWord {A : Band.Params} {z : Cursor} (h : Cursor.OK A.H z) :
    z.off<lim A :=
  Nat.lt_of_le_of_lt (Nat.le_trans h.off_le (nodes_N (a:=A) (Nat.lt_succ_self _) _))
    (limbs (by decide))

theorem Cursor.OK.codeWord {A : Band.Params} {z : Cursor} (h : Cursor.OK A.H z) :
    z.code≤A.N :=
  Nat.le_trans (Nat.le_of_lt h.code) (Nat.le_trans h.stride_le
    (Nat.le_trans (count_power A) (Nat.le_trans A.dq A.QN)))

theorem Focus.stride (h : Focus e a l q) (ht : ∀ i, 0<(q i).t) :
    Know e (fun i => (q i).stride*count (a i).H.m) := by
  apply h.regs.stride.mul h.guide.clock.count
  apply h.guide.clock.nat
  intro i
  have hp : 0<count (a i).H.m := Nat.lt_of_lt_of_le
    (Nat.mul_pos (row_pos _) (col_pos _)) (Nat.le_add_right ..)
  exact Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos hp))
    (Nat.le_trans (Nat.le_of_eq ((h.legal i).nextStride (ht i)))
    (Nat.le_trans (count_power _) (Nat.le_trans (a i).dq (a i).QN)))

end RangeMode.AG
