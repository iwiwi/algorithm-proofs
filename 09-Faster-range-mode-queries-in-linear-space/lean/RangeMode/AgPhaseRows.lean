module

public import RangeMode.AgPhaseNext

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin Probe Digits
open Sweep (Pool)

def phaseLength (a : Band.Params) := a.screen.delay+1

theorem phasePos (a : Band.Params) : 0<a.screen.delay := by
  change 0<8*a.r; have := a.big; omega

theorem phaseRange (a : Band.Params) : phaseLength a≤a.Z^2 := by
  have : 8*a.Z+1≤a.Z^2 := factorZ a (Nat.le_of_eq (Nat.pow_one _).symm)
  have := a.delay_le; unfold phaseLength; omega

theorem phaseN (a : Band.Params) : phaseLength a≤a.N :=
  Nat.le_trans (phaseRange _) (powerN _ (by decide))

theorem phaseTable_W (a : Band.Params) : phaseLength a*pairCount a≤a.W := by
  rw [Nat.mul_comm]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (phaseRange _)) (pair_budget _ (by decide))

theorem phaseTable_time (a : Band.Params) (k : Nat) :
    phaseLength a*pairCount a≤graphBill a k := by
  rw [Nat.mul_comm]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (phaseRange _)) (pair_time _ (by decide) _)

theorem recordTable_W (a : Band.Params) : a.screen.delay*recordCount a≤a.W :=
  Nat.le_trans (Nat.mul_le_mul (Nat.le_succ _) (count_pairs _)) (phaseTable_W _)

variable {I : Type} {e : Env I} {a : I → Band.Params} {p : I → Pool} {n l x y : I → Nat}

theorem Scalars.delayKnow (h : Scalars e a) : Know e (fun i => (a i).screen.delay) :=
  (h.lit 8 (by decide)).mul h.r (h.nat (fun i => Nat.le_trans (a i).delay_le (ZN _)))

theorem Scalars.phaseLength (h : Scalars e a) : Know e (fun i => AG.phaseLength (a i)) :=
  h.delayKnow.add h.room.one (h.nat (fun _ => phaseN _))

theorem Scalars.recordCount (h : Scalars e a) : Know e (fun i => AG.recordCount (a i)) := by
  have hw : Know e (fun i => recordWidth (a i)) := h.slots.add h.G
    (h.broad (fun i => by
      change recordWidth (a i) ≤ _
      have := width_G (a i); have := G_N (a i); omega))
  exact h.w.mul hw (h.square (fun _ => Nat.le_trans (count_pairs _) (pair_NN _)))

theorem PoolValues.shift (h : PoolValues e a p) (l : I → Nat) :
    PoolValues e a (fun i => phasePool (a i) (p i) (l i)) := by
  have hs i := (p i).same (a i).w (l i)
  refine ⟨⟨h.toScalars,fun i => (hs i).1.trans (h.widthG _),
      fun i => (hs i).2.2.1.trans (h.capEq _)⟩,h.dsize.congr (fun i => (hs i).2.1.symm),
    fun i => Nat.le_trans (Nat.le_of_eq (hs i).2.1) (h.depth _),?_,?_⟩
  · intro i x y k hi hl
    simp only [phasePool,(hs i).1,(hs i).2.2.2] at hi hl ⊢
    exact h.valid i _ _ _ hi hl
  intro J g f x y k hf hx hi hy hl hk
  apply (h.value hf hx (fun i => Nat.lt_of_lt_of_eq (hi i) (hs _).1)
    hy (fun i => Nat.lt_of_lt_of_eq (hl i) (hs _).1) hk).congr
  intro i; rw [phasePool,(hs _).2.2.2]

theorem KnownRows.edge {v : I → Nat → Nat → Deep.Mask}
    (h : KnownRows e n (fun i => pairCount (a i)) (fun i j => edgeTape (a i) (v i j)))
    (s : Scalars e a) (hl : Know e l) (hu : ∀ i, l i<n i)
    (hx : Know e x) (hi : ∀ i, x i<(a i).G) (hy : Know e y) (hj : ∀ i, y i<(a i).G) :
    Flag e (fun i => v i (l i) (x i) (y i)) := by
  have hb i := pair_lt (hi i) (hj i)
  have hh := (hx.addr.pair hy.addr s.G.addr s.room).know
    (s.square (fun i => Nat.le_trans (Nat.le_of_lt (hb i)) (pair_NN _)))
  apply (h.cell (Refines.refl e) hl hu hh hb).pos.congr
  intro i; simp [edgeTape,pairImage,pack,pair_fst (hj i),pair_snd (hj i)]

end RangeMode.AG
