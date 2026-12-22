module

public import RangeMode.AgPassMerge

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Sift (Acc Format)
open Thin

structure Filled {I : Type} (e : Env I) (v : I → Acc) (t : I → Nat) : Prop where
  last : Eval e (fun i => (v i).last) t
  length : Eval e (fun i => (v i).full.length) t
  field : ∀ k, Eval e (fun i => nth (v i).full k) t

variable {I : Type} {e : Env I} {v : I → Acc} {x y t s : I → Nat}
  {a : I → Band.Params} {p : I → Format} {xs : I → List Nat}

theorem Filled.congr {u : I → Acc} (h : Filled e v t) (he : ∀ i, v i=u i) : Filled e u t :=
  funext he ▸ h

theorem Filled.empty (hx : Eval e x t) : Filled e (fun i => ⟨[],x i⟩) t :=
  ⟨hx,(Know.zero _).eval _,fun k => ((Know.zero _).eval _).congr
    (fun _ => (beyond_list (xs:=[]) (Nat.zero_le k)).symm)⟩

theorem Filled.cons (h : Filled e v t) (he : Room e) (hx : Eval e x t)
    (hw : Word e (fun i => (v i).full.length+1)) :
    Filled e (fun i => ⟨x i::(v i).full,(v i).last⟩) t := by
  refine ⟨h.last,h.length.add (he.one.eval _) hw,?_⟩
  intro k; cases k with
  | zero => exact hx
  | succ k => exact h.field k

theorem Filled.casesLE (hx : Know e x) (hy : Know e y)
    (hl : Filled (e.cut (fun i => x i≤y i)) (fun i => v i.val) (fun i => t i.val))
    (hr : Filled (e.cut (fun i => y i<x i)) (fun i => v i.val) (fun i => t i.val)) :
    Filled e v t :=
  ⟨Eval.casesLE hx hy hl.last hr.last,Eval.casesLE hx hy hl.length hr.length,
    fun k => Eval.casesLE hx hy (hl.field k) (hr.field k)⟩

theorem Filled.record (h : Filled e v t) (he : Room e) (s : I → Nat) :
    Writes e (fun _ => 4) (fun i => (v i).record) t s := by
  apply (Writes.single he h.last).join (m:=fun _ => 3) (w:=fun i => Packed.Plan.record (v i).full)
  apply (Writes.single he h.length).join (m:=fun _ => 2) (w:=fun i k => (nth (v i).full k : Int))
  apply ((Writes.single he (h.field 0)).join (Writes.single he (h.field 1))).congr
  intro i j hj
  rcases (show j=0 ∨ j=1 by omega) with rfl|rfl <;> rfl

theorem Codec.fill (n : Nat) (hn : n≤2) (h : Codec e a p) (hx : RandomList e xs)
    (hl : ∀ i, (xs i).length≤(n+1)*(p i).a) :
    Filled e (fun i => Acc.fill (p i) n (xs i)) (fun i => (a i).Z^3) := by
  induction n generalizing I e a p xs with
  | zero => exact Filled.empty (h.encoding hx (by simpa using hl))
  | succ n ih =>
    apply Filled.casesLE h.slots hx.1
    · have hw : Word e (fun i => (xs i).length) := h.broad (fun i =>
        Nat.le_trans (hl i) (Nat.mul_le_mul (by omega) (h.slotLimit i)))
      have hd := hx.drop h.slots hw
      have ht := h.encoding (hx.take h.slots) (fun _ => List.length_take_le ..)
      have hf := e.on_refines (Subtype.val (p:=fun i => (p i).a≤(xs i).length))
      have hk : ∀ i, ((xs i).drop (p i).a).length≤(n+1)*(p i).a := by
        intro i
        rw [List.length_drop]
        have hu := hl i; rw [Nat.succ_mul] at hu; omega
      have hu := ih (by omega) (h.pull hf) (hd.pull hf) (fun _ => hk _)
      apply (hu.cons (h.room.pull hf) (ht.pull hf) _).congr
      · intro i; rw [Acc.fill,ite_eq_right (Nat.not_lt_of_le i.property)]
      apply (h.pull hf).broad
      intro i
      have := (fill_mag (p i.val) n _ (hk i.val)).2.1
      have := NN (a i.val)
      omega
    have hf := e.on_refines (Subtype.val (p:=fun i => (xs i).length<(p i).a))
    apply (Filled.empty ((h.pull hf).encoding (hx.pull hf)
      (fun i => Nat.le_of_lt i.property))).congr
    intro i; rw [Acc.fill,ite_eq_left i.property]

end RangeMode.AG
