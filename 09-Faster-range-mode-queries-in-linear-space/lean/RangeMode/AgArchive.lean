module

public import RangeMode.AgPhaseSchedule

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin Probe Digits
open Sweep (Pool)

def ledger (a : Band.Params) (p : Pool) (l : Nat) := recordTape (phasePool a p l)
def archive (a : Band.Params) (p : Pool) := pack (recordCount a) (ledger a p)

variable {I J : Type} {e : Env I} {g : Env J} {f : J → I} {a : I → Band.Params}
  {p : I → Pool} {l x y : I → Nat}

structure Archive (e : Env I) (a : I → Band.Params) (p : I → Pool) : Prop
    extends PoolValues e a p where
  table : Phases e a p (fun i => phaseLength (a i))
  rows : KnownRows e (fun i => (a i).screen.delay) (fun i => recordCount (a i))
    (fun i => ledger (a i) (p i))

theorem Archive.pull (h : Archive e a p) (hf : Refines e g f) :
    Archive g (fun i => a (f i)) (fun i => p (f i)) :=
  ⟨h.toPoolValues.pull hf,h.table.pull hf,h.rows.pull hf⟩

theorem Archive.step (h : Archive e a p) (hx : Know e x) (hi : ∀ i, x i<(a i).G)
    (hy : Know e y) (hj : ∀ i, y i<(a i).G) :
    Flag e (fun i => (phasePool (a i) (p i) (a i).screen.delay).E (x i) (y i)) :=
  h.table.edge (v:=fun i j => (phasePool (a i) (p i) j).E) h.toScalars h.delayKnow
    (fun _ => Nat.lt_succ_self _) hx hi hy hj

theorem Archive.picks (h : Archive e a p) (hl : Know e l) (hi : ∀ i, l i<(a i).screen.delay) :
    Picks e a (fun i => phasePool (a i) (p i) (l i)) (fun i => (a i).w) := by
  have hs := h.shift l
  refine ⟨hs.toPoolShape,h.w,hs.length,?_⟩
  intro J g f j x hf hj hj' hx hx'
  have hh i := pair_lt (hj' i) (hx' i)
  have hu i := Nat.lt_of_lt_of_eq (hh i) (show _=recordCount (a (f i)) by
    rw [hs.size_eq]; rfl)
  have hk := (hj.addr.pair hx.addr (hs.length.pull hf).addr (h.room.pull hf)).know
    ((h.toScalars.pull hf).square (fun i => Nat.le_trans (Nat.le_of_lt (hu i))
      (Nat.le_trans (count_pairs _) (pair_NN _))))
  apply (h.rows.cell hf (hl.pull hf) (fun _ => hi _) hk hu).congr
  intro i; rw [ledger,recordTape,pack,pair_fst (hx' i),pair_snd (hx' i)]

def chosenPhase (a : Band.Params) (p : Pool) (x y : Nat) :=
  Directory.champion (fun l => bit (light a (phasePool a p l) x y)) a.screen.delay

theorem Archive.phase (h : Archive e a p) (hx : Know e x) (hi : ∀ i, x i<(a i).G)
    (hy : Know e y) (hj : ∀ i, y i<(a i).G) :
    Eval e (fun i => chosenPhase (a i) (p i) (x i) (y i)) (fun i => edgeWork (a i) 9) := by
  have hv : Access e (fun i => (a i).screen.delay)
      (fun i l => bit (light (a i) (phasePool (a i) (p i) l) (x i) (y i)))
      (fun i => edgeWork (a i) 7) := by
    constructor
    intro J g f l hf hl hl'
    have hu := (h.pull hf).shift l
    exact (hu.shortTest ((h.pull hf).picks hl hl') (hx.pull hf)
      (fun i => Nat.lt_of_lt_of_eq (hi _) (hu.widthG i).symm) (hy.pull hf)
      (fun i => Nat.lt_of_lt_of_eq (hj _) (hu.widthG i).symm)).bit
  exact (hv.argmax h.room h.delayKnow (fun _ => phasePos _)).mono
    (fun i => edge_step _ (Nat.le_trans (a i).delay_le (Nat.le_of_eq (Nat.pow_one _).symm))
      (Nat.le_refl _))

end RangeMode.AG
