module

public import RangeMode.AgFormatCode

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Sift (Format)
open Thin Probe

def cutList (p : Format) (xs : List Nat) := p.split xs.length xs

theorem cut_count (p : Format) (xs : List Nat) :
    (cutList p xs).length≤xs.length := by
  rw [cutList,split_length p (Nat.le_refl _)]
  exact chunks_bound p.ha

variable {I : Type} {e : Env I} {a : I → Band.Params} {p : I → Format}
  {x : I → List Nat} {j n t s : I → Nat}

theorem Codec.slotLimit (h : Codec e a p) (i : I) : (p i).a≤(a i).N :=
  Nat.le_trans (p i).slots (Nat.le_trans (h.fit i) (Nat.le_trans (a i).tiny (ZN _)))

theorem Codec.cutLength (h : Codec e a p) (hx : RandomList e x)
    (hl : ∀ i, (x i).length≤(p i).n) :
    Know e (fun i => (cutList (p i) (x i)).length) := by
  have hp := hx.1.add h.slots (h.broad (fun i => by
    have := Nat.le_trans (hl i) (h.small i); have := h.slotLimit i; omega))
  exact ((hp.sub h.room.one).div h.slots).congr (fun i =>
    (split_length (p i) (Nat.le_refl (x i).length)).symm)

theorem Codec.cuts (h : Codec e a p) (hx : RandomList e x)
    (hl : ∀ i, (x i).length≤(p i).n) :
    Access e (fun i => (cutList (p i) (x i)).length)
      (fun i => nth (cutList (p i) (x i))) (fun i => (a i).Z^3) := by
  constructor
  intro J g f k hf hk hi
  have hp := h.pull hf
  have hu (i) := Nat.le_trans (hl (f i)) (h.small _)
  have hh i := Nat.le_trans (Nat.le_of_lt (hi i)) (Nat.le_trans (cut_count ..) (hu i))
  have hd := hk.mul hp.slots (hp.square (fun i => by
    rw [Nat.pow_two]; exact Nat.mul_le_mul (hh i) (hp.slotLimit i)))
  have hs := ((hx.pull hf).drop hd (hp.nat hu)).take hp.slots
  exact (hp.encoding hs (fun _ => List.length_take_le _ _)).congr
    (fun i => (split_cell _ (hi i)).symm)

theorem Writes.single (he : Room e) (hx : Eval e j t) :
    Writes e (fun _ => 1) (fun i _ => (j i : Int)) t s :=
  (Writes.nat (t:=t) (r:=fun i _ => j i) he.one ⟨fun hf _ _ => hx.pull hf⟩).atTime 2
    (fun i => by simp [steps]; omega)

theorem Writes.listRecord (he : Room e) (hn : Know e (fun i => (x i).length))
    (hv : Access e (fun i => (x i).length) (fun i => nth (x i)) t) :
    Writes e (fun i => 1+(x i).length) (fun i => Packed.Plan.record (x i))
      (fun i => steps (x i).length (t i)) s :=
  (Writes.single he (hn.eval _)).join (Writes.nat hn hv)

theorem Codec.record (h : Codec e a p) (hx : RandomList e x)
    (hl : ∀ i, (x i).length≤(p i).n) (s : I → Nat) :
    Writes e (fun i => 1+(cutList (p i) (x i)).length)
      (fun i => Packed.Plan.record (cutList (p i) (x i)))
      (fun i => (a i).Z^15) s :=
  (Writes.listRecord (x:=fun i => cutList (p i) (x i)) h.room
    (h.cutLength hx hl) (h.cuts hx hl)).mono (fun i => step_by (a i)
      (Nat.le_trans (cut_count _ _) (Nat.le_trans (hl i) (h.nLimit i)))
        (Nat.le_refl ((a i).Z^3)))

end RangeMode.AG
