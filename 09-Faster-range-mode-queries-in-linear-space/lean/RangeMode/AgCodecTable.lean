module

public import RangeMode.AgPrints

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Sift (Format)
open Thin Probe

variable {I : Type} {e : Env I} {a : I → Band.Params} {p : I → Format}
  {j n t s : I → Nat} {x : I → List Nat}

theorem padded_access (hn : Know e (fun i => (x i).length))
    (hv : Access e (fun i => (x i).length) (fun i => nth (x i)) t) (n : I → Nat) :
    Access e n (fun i => nth (x i)) t := by
  constructor
  intro J g f k hf hk _
  apply Eval.casesLE (hn.pull hf) hk
  · apply ((Know.zero _).eval _).congr
    exact fun i => (beyond_list i.property).symm
  exact hv.get (hf.trans (g.on_refines _)) (hk.cut _) (fun i => i.property)

theorem Prints.record (he : Room e) (hn : Know e n) (hl : Know e (fun i => (x i).length))
    (ht : ∀ i, 0<t i)
    (hv : Access e (fun i => (x i).length) (fun i => nth (x i)) t) :
    Prints e (fun i => 1+n i) (fun i => Packed.Plan.record (x i)) t s :=
  Prints.append (Prints.make (Writes.single he (hl.eval t)) (fun _ => by decide))
    (Prints.nat hn ht (padded_access hl hv n))

theorem Codec.table (h : Codec e a p) (s : I → Nat) :
    Prints e (fun i => (p i).cells) (fun i => (p i).table) (fun i => (a i).Z^3) s := by
  apply Prints.grid (m:=fun i => 1+(p i).a)
    (w:=fun i c => Packed.Plan.record ((p i).read c)) h.size
    (fun _ => Nat.add_pos_left (by decide) _) (fun _ => Nat.pow_pos (Band.Params.zp _))
  intro J g f c hf hc hi
  have hh := h.pull hf
  exact Prints.record hh.room hh.slots (hh.readLength hc)
    (fun _ => Nat.pow_pos (Band.Params.zp _)) (hh.reading hc hi)

theorem Codec.read (h : Codec e a p) (hj : Know e j) (hi : ∀ i, j i<(p i).size)
    (s : I → Nat) :
    Produces e (fun i => (p i).read (j i)) (fun i => (a i).Z^5) s := by
  have hp := Writes.nat (h.readLength hj) (h.reading hj hi) (s:=s)
  apply hp.mono
  intro i
  rw [Format.read_len]
  exact step_by (a i) (Nat.le_trans (Format.len_le (hi i)) (h.tZ i)) (Nat.le_refl _)

end RangeMode.AG
