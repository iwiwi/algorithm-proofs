module

public import RangeMode.MachineRepeat
public import RangeMode.ConcreteSample
public import RangeMode.ConcreteFinish

@[expose] public section

namespace RangeMode.Concrete
open RAM Machine Machine.Cmd Fringe

def scoreExp (e : Exp) :=
  W (K 7 * R 0 + e * R 5 + R 9) - W (K 7 * R 0 + e * R 5 + R 8)

def keyExp (e : Exp) := W (K 5 * R 0 + e)

def putBest (e : Exp) := set 12 (keyExp e) ;;ₘ set 13 (scoreExp e)

def highStep :=
  cond (scoreExp (R 14)) (R 13) skip (putBest (R 14)) ;;ₘ set 14 (R 14 + K 1)

def high := putBest (K 0) ;;ₘ set 14 (K 0) ;;ₘ loop (R 14) (R 6) highStep

def scores (A : List Nat) (g b i j h : Nat) :=
  freq A (i*2^b) (j*2^b) (sample A (2^g) h)

structure Aligned (n g b L i j : Nat) (r : Tape) : Prop where
  basic : Params n g b L r
  left : r 8 = i
  right : r 9 = j
  start : r 10 = i*2^b
  stop : r 11 = j*2^b

theorem Aligned.keep {n g b L i j r u k} (h : Aligned n g b L i j r) (hk : Keep k r u)
    (hl : 12 ≤ k := by decide) : Aligned n g b L i j u :=
  ⟨h.basic.keep hk (by omega),(hk 8 (by omega)).trans h.left,(hk 9 (by omega)).trans h.right,
    (hk 10 (by omega)).trans h.start,(hk 11 (by omega)).trans h.stop⟩

theorem prefixDiff {A : List Nat} {b s i j} (hij : i ≤ j) (k : Nat) :
    pre A s (2^b) k j = pre A s (2^b) k i +
      freq A (i*2^b) (j*2^b) (sample A s k) :=
  Positions.count_diff A _ (Nat.mul_le_mul_right _ hij)

theorem goodScore {A : List Nat} {m : Tape} {g b L i j}
    (h : Linear.Scale A.length g b L) (hm : Prefix A (2^g) (2^b) m)
    (hij : i ≤ j) (hj : j < 2^g)
    {r : Tape} (ha : Aligned A.length g b L i j r)
    {e : Exp} {k} (hk : k < 2^b) (he : Good (cap A.length) r m e k) :
    Good (cap A.length) r m (scoreExp e) (scores A g b i j k) ∧
    Good (cap A.length) r m (keyExp e) (sample A (2^g) k) := by
  have hi : i < 2^g := by omega
  have ht := h.hn
  have hn := h.high
  have hp := h.small
  have hv := h.product
  have h1 := pair_lt hk hi
  have h2 := pair_lt hk hj
  have h3 := hm.count k i hk hi
  have h4 := hm.count k j hk hj
  have h5 := hm.key k hk
  have h6 := prefixDiff (A := A) (b := b) (s := 2^g) hij k
  have h7 := freq_bounded A (i*2^b) (j*2^b) (sample A (2^g) k)
  obtain ⟨⟨l,_,s,_,_⟩,left,right,_,_⟩ := ha
  obtain ⟨hok,heq⟩ := he
  unfold cap at *
  unfold scoreExp keyExp scores
  msimp <;> omega

end RangeMode.Concrete
