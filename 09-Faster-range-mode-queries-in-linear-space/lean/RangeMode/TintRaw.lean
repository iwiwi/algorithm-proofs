module

public import RangeMode.TintResidue

@[expose] public section

namespace RangeMode.Tint
open Probe Packed Thin Digits Deep Fringe Ladder Meet Clip Sweep

/-- The compact list and the first big list use unshifted X.
The second big list uses Y plus the supplied offset. -/
structure Raw where
  S : Mask
  T : Mask
  F : Mask
  X : Vec
  Y : Vec
  c : Nat

namespace Raw

def hit (x : Raw) : Mask := fun k => x.S k && x.T k && decide (x.Y k+x.c = x.X k)
def falseAt (x : Raw) (m : Nat) : Mask := fun k => spurious (x.Y k) (x.X k) x.c m

def term (x : Raw) (p : Kit) (j a : Nat) :=
  weight p.width (p.part (x.falseAt (floorMod p+a)) j)

def error (x : Raw) (p : Kit) (m : Vec) : Mask :=
  fun k => x.falseAt (m (k/p.width)) k

structure Good (x : Raw) (p : Kit) (L : Nat) : Prop where
  manyS : p.many x.S
  manyT : p.many x.T
  few : p.few x.F
  X : Deep.Bounded p.span L x.X
  Y : Deep.Bounded p.span L x.Y
  shift : x.c < 2^L
  small : weight p.span x.hit ≤ p.B

theorem avg {x : Raw} {p : Kit} {L : Nat} (h : x.Good p L) (hg : Register L p.t) :
    total (floorMod p) (fun a => total p.groups (fun j => x.term p j a)) ≤ floorMod p*p.B := by
  apply Nat.le_trans _ (enough hg h.Y h.X h.shift)
  exact Nat.le_of_eq (total_congr fun _ _ => p.split_sum _)

theorem error_size (x : Raw) (p : Kit) (s : Vec) :
    weight p.span (x.error p (fun j => floorMod p+s j)) =
      total p.groups (fun j => x.term p j (s j)) := by
  rw [← p.split_sum]
  apply total_congr; intro j _
  apply total_congr; intro k hk
  change bit (x.falseAt (floorMod p+s (pair p.width j k/p.width)) _) = _
  rw [pair_fst hk]; rfl

end Raw

def draft (p : Kit) (R : Nat) (jobs : Nat → Raw) : Balance.Table where
  requests := R
  choices := floorMod p
  rounds := p.groups
  cap := p.Z^4
  options := Nat.pow_pos (by decide)
  value := fun i => (jobs i).term p

def schedule (p : Kit) (R : Nat) (jobs : Nat → Raw) : Vec :=
  fun j => floorMod p+(draft p R jobs).game.seed j

def Legal (p : Kit) (m : Vec) := ∀ i, 0 < m i ∧ m i < p.base

theorem legal (p : Kit) (R : Nat) (jobs : Nat → Raw) :
    Legal p (schedule p R jobs) := by
  intro i
  have hp : 0 < floorMod p := Nat.pow_pos (by decide)
  have hl : 2*floorMod p=p.base := by
    have := p.tp
    rw [floorMod,startMod,← Nat.pow_succ',show (2*p.t-1).succ=2*p.t by omega]; rfl
  have hv : (draft p R jobs).game.seed i < floorMod p := (draft p R jobs).game.seed_lt i
  unfold schedule; omega

theorem errors {p : Kit} {R L l i : Nat} {jobs : Nat → Raw} (h : Range p R L)
    (hi : i < R) (hg : Register l p.t) (hj : (jobs i).Good p l) :
    weight p.span ((jobs i).error p (schedule p R jobs)) ≤ 6*p.B := by
  have ht : (draft p R jobs).Fits := fun _ _ _ _ _ _ =>
    Nat.le_trans (Subset.weight_bound ..) (Nat.le_trans (wide_section p)
      (by simpa using! ((p.index 0).bigger (by decide : 1 ≤ 4))))
  have hv : total p.groups (fun j => (jobs i).term p j ((draft p R jobs).game.seed j)) <
      L*(4*(p.Z^4+1))+4*(p.B+p.groups) :=
    Balance.Table.simultaneous ht h.room hi (Raw.avg hj hg)
  have hh : 4*p.groups ≤ p.B := by
    have hx : 4 ≤ p.t := Nat.le_trans (by decide) p.z.wide
    rw [← p.count,Nat.mul_comm]
    exact Nat.mul_le_mul_left _ hx
  unfold schedule
  rw [Raw.error_size]
  have := h.big; omega

end RangeMode.Tint
