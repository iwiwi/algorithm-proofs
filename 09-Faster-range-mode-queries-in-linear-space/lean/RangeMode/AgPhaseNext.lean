module

public import RangeMode.AgPairBuild

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin Probe Deep
open Sweep (Pool)

def light (a : Band.Params) (p : Pool) (x y : Nat) :=
  decide (a.w*Deep.weight p.d (p.step a.w x y)≤8*p.d)
def edgeTape (a : Band.Params) (b : Nat → Deep.Mask) := pairImage a (fun x y => bit (b x y))
def phasePool (a : Band.Params) (p : Pool) := p.phases a.w
def phaseTape (a : Band.Params) (p : Pool) (l : Nat) := edgeTape a (phasePool a p l).E

theorem next_pool (a : Band.Params) (p : Pool) (l : Nat) :
    phaseTape a p (l+1)=edgeTape a ((phasePool a p l).pending a.w) := rfl

theorem pending_light (a : Band.Params) (p : Pool) (x y : Nat) :
    (p.E x y && !light a p x y) = p.pending a.w x y := by
  unfold Pool.pending light
  apply congrArg (fun b => p.E x y && b)
  apply Bool.eq_iff_iff.mpr; simp [Nat.not_le]

variable {I : Type} {e : Env I} {a : I → Band.Params} {p : I → Pool} {x y : I → Nat}

theorem PoolValues.shortTest (h : PoolValues e a p) (u : Picks e a p (fun i => (a i).w))
    (hx : Know e x) (hi : ∀ i, x i<(p i).G) (hy : Know e y) (hl : ∀ i, y i<(p i).G) :
    Test e (fun i => light (a i) (p i) (x i) (y i)) (fun i => edgeWork (a i) 7) := by
  have hd i := Nat.le_trans (h.depth i) (dN _)
  have ht := countBits (b:=fun i => (p i).step (a i).w (x i) (y i))
    (t:=fun i => (a i).Z^6) h.room h.dsize (h.nat hd)
    (fun hf hk _ => (h.pull hf).live (u.pull hf) (fun _ => Nat.le_refl _)
      (hx.pull hf) (fun _ => hi _) (hy.pull hf) (fun _ => hl _) hk)
  refine (Test.le h.room ((h.w.eval _).mul ht (h.square ?_))
    (((h.lit 8 (by decide)).mul h.dsize (h.broad ?_)).eval _)).mono ?_
  · intro i; rw [Nat.pow_two]; exact Nat.mul_le_mul
      (Nat.le_trans (w_Z _) (ZN _)) (Nat.le_trans (weight_length ..) (hd i))
  · intro i; have := hd i; omega
  intro i; exact scale_by _ (h.depth i) (Nat.le_refl _)

theorem PhaseData.dropTest (h : PhaseData e a p) (u : Picks e a p (fun i => (a i).w))
    (hx : Know e x) (hi : ∀ i, x i<(p i).G) (hy : Know e y) (hl : ∀ i, y i<(p i).G) :
    Test e (fun i => (p i).pending (a i).w (x i) (y i)) (fun i => edgeWork (a i) 10) := by
  have hb := (h.eligible (Refines.refl _) hx hi).get (Refines.refl _) hy hl
  apply (((hb.atTime _).and ((h.shortTest u hx hi hy hl).neg h.room)).congr
    (fun _ => pending_light ..)).mono
  exact fun _ => edge_mono _ (by decide)

theorem Cached.resize {n m : I → Nat} {v : I → Thin.Mem} (hc : Cached e n v)
    (he : ∀ i, n i=m i) : Cached e m v := funext he ▸ hc

theorem PhaseData.next (h : PhaseData e a p) :
    Writes e (fun i => pairCount (a i)) (fun i => edgeTape (a i) ((p i).pending (a i).w))
      (fun i => graphBill (a i) 10) (fun i => 24*(a i).W) := by
  have ha i := Nat.le_trans (count_pairs (a i)) (pair_W _)
  refine h.records.usingTable (b:=fun _ => 0) (fun i => by have := ha i; omega)
    (fun i => by dsimp; have := ha i; have := Wp (a i); omega)
    (fun i => Nat.le_trans (count_pairs _) (pair_bill _ _)) (fun _ => pair_bill _ _) ?_
  intro J g f hf hc
  have z := h.pull hf
  have hm := hc.resize (m:=fun i => (a (f i)).w*recordSize (p (f i)))
    (fun i => by rw [z.size_eq]; rfl)
  have u : Picks g (fun i => a (f i)) (fun i => p (f i)) (fun i => (a (f i)).w) :=
    ⟨z.toPoolShape,hm.rows z.room z.w z.length⟩
  apply z.printPairs 10
  intro K l t x y ht hx hi hy hl
  have q := z.pull ht
  exact (q.dropTest (u.pull ht) hx (fun i => by rw [q.widthG]; exact hi i)
    hy (fun i => by rw [q.widthG]; exact hl i)).bit

end RangeMode.AG
