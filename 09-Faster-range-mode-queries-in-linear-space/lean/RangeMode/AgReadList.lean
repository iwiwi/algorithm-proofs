module

public import RangeMode.AgUntypedUnary

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin

variable {I : Type} {e : Env I} {v : I → List Nat} {n x m t s : I → Nat}

theorem RandomList.take (p : RandomList e v) (hn : Know e n) :
    RandomList e (fun i => (v i).take (n i)) := by
  refine ⟨(hn.min p.1).congr (by simp),⟨?_⟩⟩
  intro J g f x hf hx hi
  have hh i := hi i
  simp only [List.length_take] at hh
  apply ((p.pull hf).cell hx (fun i => Nat.lt_of_lt_of_le (hh i) (Nat.min_le_right ..))).congr
  intro i
  rw [nth_in (hi i),List.getElem_take,nth_in]

theorem RandomList.drop (p : RandomList e v) (hn : Know e n)
    (hl : Word e (fun i => (v i).length)) :
    RandomList e (fun i => (v i).drop (n i)) := by
  refine ⟨(p.1.sub hn).congr (by simp),⟨?_⟩⟩
  intro J g f x hf hx hi
  have hh i : n (f i)+x i<(v (f i)).length := by
    have := hi i; rw [List.length_drop] at this; omega
  apply ((p.pull hf).cell ((hn.pull hf).add hx
    ((hl.pull hf).le (fun i => Nat.le_of_lt (hh i)))) hh).congr
  intro i; rw [nth_in (hi i),List.getElem_drop,nth_in]

theorem RandomList.default (p : RandomList e v) (hx : Know e x) (hm : Know e m) :
    Know e (fun i => (v i)[x i]?.getD (m i)) := by
  apply Know.casesLE p.1 hx
  · apply (hm.cut _).congr
    intro i; simp [List.getElem?_eq_none i.property]
  apply (p.padded hx).cut _ |>.congr
  intro i; simp [nth,List.getElem?_eq_getElem i.property]

theorem record_length (xs : List Nat) :
    listCells (recode xs)=Packed.Plan.record xs := by
  funext i; cases i with
  | zero => rfl
  | succ i =>
    simp [Packed.Plan.record,listCells,recode,nth,Thin.append]

theorem RandomList.recode (p : RandomList e v) (he : Room e)
    (hl : Word e (fun i => (v i).length+1)) :
    RandomList e (fun i => AG.recode (v i)) := by
  refine ⟨p.1.add he.one hl,⟨?_⟩⟩
  intro J g f x hf hx hi
  apply Know.casesLE (he.one.pull hf) hx
  · apply ((p.pull hf).padded (hx.sub (he.one.pull hf)) |>.cut _).congr
    intro i
    have := i.property
    simp only [AG.recode,nth]
    cases hh : x i.val with
    | zero => omega
    | succ k => simp
  apply ((p.1.pull hf).cut _).congr
  intro i; rw [show x i.val=0 from by have := i.property; omega]; rfl

theorem RandomList.record (p : RandomList e v) (he : Room e)
    (hl : Word e (fun i => (v i).length+1)) (s : I → Nat) :
    Writes e (fun i => 1+(v i).length) (fun i => Packed.Plan.record (v i))
      (fun i => 1+(v i).length) s := by
  have h i : (AG.recode (v i)).length=1+(v i).length := Nat.add_comm _ _
  have hp := ((p.recode he hl).produce (s:=s)).mono (fun i => Nat.le_of_eq (h i))
  apply (Writes.resize hp h).congr
  intro i j _; exact congrFun (record_length _) _

end RangeMode.AG
