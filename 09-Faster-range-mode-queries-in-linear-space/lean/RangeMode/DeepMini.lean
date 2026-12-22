module

public import RangeMode.DeepSeed

@[expose] public section

namespace RangeMode.Deep
open Probe Packed Thin Digits

/-- First reduce the universe of keys to 2w bits. If no tested
modulus works, use the full domain. The latter branch is unreachable
at the scheme parameters. -/
def residueClash (r : Nat) (f : Vec) (q : Nat) :=
  total (r*r) fun i => bit (decide (rows r f i%q = cols r f i%q ∧ rows r f i ≠ cols r f i))

def half (w : Nat) := 2^(2*w-1)
def trial (w r : Nat) (f : Vec) := Run.step (residueClash r f) (half w) 1
def modulus (w r : Nat) (f : Vec) :=
  let q := trial w r f
  if residueClash r f q = 0 then q else 0

theorem mod_bound {w : Nat} (hw : 0 < w) (r : Nat) (f : Vec) :
    modulus w r f < 2^(2*w) := by
  have hp : 0 < half w := Nat.pow_pos (by decide)
  have hu : 2*half w = 2^(2*w) := by
    rw [half,← Nat.pow_succ',show (2*w-1).succ = 2*w by omega]
  have h : trial w r f < 2*half w := (Run.step_range _ hp _).2
  dsimp only [modulus]; split <;> omega

theorem split_mod {r i j : Nat} {f : Vec} (w : Nat) (hi : i < r) (hj : j < r)
    (h : f i % modulus w r f = f j % modulus w r f) : f i = f j := by
  dsimp only [modulus] at h
  split at h
  · rename_i he
    by_cases hf : f i = f j
    · exact hf
    have hv := one_term (pair_lt hi hj) (fun u => bit (decide
      (rows r f u%trial w r f = cols r f u%trial w r f ∧ rows r f u ≠ cols r f u)))
    unfold residueClash at he
    rw [he] at hv
    simp [rows,cols,pair_fst hj,pair_snd hj,h,hf,bit] at hv
  · simpa using h

def reduce (m : Nat) (f : Vec) : Vec := fun i => f i%m
def cap (b w m : Nat) := if m = 0 then b else 2*w
def magic (b w r : Nat) (f : Vec) :=
  let m := modulus w r f
  pair (2^(2*w)) (color (cap b w m) w r (reduce m f)) m

def localHash (b w k x : Nat) :=
  let m := k%2^(2*w)
  hash (cap b w m) w (k/2^(2*w)) (x%m)

theorem local_bound {b w : Nat} (h : w ≤ b) (k x : Nat) :
    localHash b w k x < 2^w := by
  unfold localHash; apply hash_bound; unfold cap; split <;> omega

theorem reveal {w : Nat} (hw : 0 < w) (b r : Nat) (f : Vec) (i : Nat) :
    let m := modulus w r f
    localHash b w (magic b w r f) (f i) =
      hash (cap b w m) w (color (cap b w m) w r (reduce m f)) (reduce m f i) := by
  have h := mod_bound hw r f
  simp only [localHash,magic,reduce,pair_fst h,pair_snd h]

theorem perfect_small {b w r : Nat} {f : Vec} (h : w ≤ b)
    (hu : Bounded r b f) (hs : 6*(r*r) < 2^w)
    {i j : Nat} (hi : i < r) (hj : j < r)
    (he : localHash b w (magic b w r f) (f i) = localHash b w (magic b w r f) (f j)) :
    f i = f j := by
  have hw : 0 < w := by
    by_cases hz : w = 0
    · rw [hz,Nat.pow_zero] at hs
      have := Nat.mul_pos (Nat.zero_lt_of_lt hi) (Nat.zero_lt_of_lt hi); omega
    · omega
  let m := modulus w r f
  have hh : Bounded r (cap b w m) (reduce m f) := by
    intro a ha
    rw [cap,reduce]; split
    · rename_i hx; rw [hx,Nat.mod_zero]; exact hu a ha
    · rename_i hx
      exact Nat.lt_trans (Nat.mod_lt _ (show 0 < m by omega)) (mod_bound hw _ _)
  rw [reveal hw,reveal hw] at he
  exact split_mod w hi hj (perfect (by unfold cap; split <;> omega) hh hs hi hj he)

end RangeMode.Deep
