module

public import RangeMode.AgFillIndex

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Sift (Acc Format)

def accCell (v : Acc) (k : Nat) :=
  if k=0 then v.last else if k=1 then v.full.length else nth v.full (k-2)

theorem acc_cell (v : Acc) (k : Nat) : (accCell v k : Int)=v.record k := by
  match k with
  | 0 | 1 => rfl
  | n+2 =>
    simp [accCell,Acc.record,Packed.Plan.record,Thin.append,nth]

variable {I : Type} {e : Env I} {a : I → Band.Params} {p : I → Format}
  {x : I → List Nat} {k : I → Nat}

theorem Codec.chunkCount (h : Codec e a p) (hx : RandomList e x) :
    Know e (fun i => completeChunks (p i) (p i).n (x i)) :=
  h.n.min (hx.1.div h.slots)

theorem Codec.chunkStart (h : Codec e a p) (hk : Know e k) (hu : ∀ i, k i≤(p i).n) :
    Know e (fun i => k i*(p i).a) :=
  hk.mul h.slots (h.square (fun i => by
    rw [Nat.pow_two]; exact Nat.mul_le_mul (Nat.le_trans (hu i) (h.small i)) (h.slotLimit i)))

theorem Codec.fillLength (h : Codec e a p) (hl : ∀ i, (x i).length≤(p i).n+(p i).a) :
    Word e (fun i => (x i).length) := by
  apply h.broad
  intro i; have := hl i; have := h.small i; have := h.slotLimit i; omega

theorem Codec.finalChunk (h : Codec e a p) (hx : RandomList e x)
    (hl : ∀ i, (x i).length≤(p i).n+(p i).a) :
    Eval e (fun i => (Acc.fill (p i) (p i).n (x i)).last) (fun i => (a i).Z^3) := by
  have hd := h.chunkStart (h.chunkCount hx) (fun _ => Nat.min_le_left ..)
  refine (h.encoding (hx.drop hd (h.fillLength hl)) ?_).congr (fun _ => (fill_last ..).symm)
  intro i
  apply complete_limit
  rw [Nat.succ_mul]
  exact Nat.le_trans (hl i) (Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (p i).ha) _)

theorem Codec.fullChunk (h : Codec e a p) (hx : RandomList e x)
    (hl : ∀ i, (x i).length≤(p i).n+(p i).a) (hk : Know e k) (hu : ∀ i, k i≤(p i).n) :
    Eval e (fun i => nth (Acc.fill (p i) (p i).n (x i)).full (k i))
      (fun i => (a i).Z^3) := by
  have ht := (hx.drop (h.chunkStart hk hu) (h.fillLength hl)).take h.slots
  apply (h.encoding ht (fun _ => List.length_take_le ..)).letVal
  intro g hf hc
  exact (((hk.pull hf).ltIf ((h.chunkCount hx).pull hf) hc (Know.zero _)).eval _).congr
    (fun _ => (fill_field ..).symm)

theorem Codec.accCell (h : Codec e a p) (hx : RandomList e x)
    (hl : ∀ i, (x i).length≤(p i).n+(p i).a) (hk : Know e k)
    (hu : ∀ i, k i<1+(1+(p i).n)) :
    Eval e (fun i => AG.accCell (Acc.fill (p i) (p i).n (x i)) (k i))
      (fun i => (a i).Z^3) := by
  have ht := h.fullChunk hx hl (hk.sub h.room.two) (fun i => by have := hu i; omega)
  have hc := (h.chunkCount hx).congr (fun _ => (fill_count ..).symm)
  apply (h.finalChunk hx hl).afterPair ht
  intro g hf hy hz
  exact (hk.pull hf).eqIf (Know.zero _) hy
    ((hk.pull hf).eqIf (h.room.one.pull hf) (hc.pull hf) hz)

end RangeMode.AG
