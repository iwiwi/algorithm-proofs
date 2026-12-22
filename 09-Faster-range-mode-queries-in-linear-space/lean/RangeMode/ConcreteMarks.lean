module

public import RangeMode.ConcreteSamples

@[expose] public section

namespace RangeMode.Concrete
open RAM Machine Machine.Cmd Fringe

def rawBase (n : Nat) := 32*n
def rankBase (n : Nat) := 36*n

def writeRaw :=
  set 10 (K 32 * R 0) ;;ₘ set 16 (R 8 * R 6) ;;ₘ fill true

theorem raw_spec {A : List Nat} {g b L} (h : Linear.Scale A.length g b L)
    {m : Tape} (hm : Positions.Correct A (occ A.length m))
    {r : Tape} (hr : Params A.length g b L r)
    {i} (hi : i < 2^g) (h8 : r 8 = i) :
    ∃ u v, Keep 9 r u ∧ Keep (rawBase A.length) m v ∧
      RowPart v (rawBase A.length) (2^g+1) (Interior.raw A g b i) ∧
      Exec (cap A.length) writeRaw r m u v (2+30*A.length) := by
  let a := put (put r 10 (rawBase A.length)) 16 (i*2^b)
  have ka : Keep 9 r a := ((Keep.self r _).edit 10 _).edit 16 _
  have h10 : a 10 = rawBase A.length := by simp [a,put]
  have h16 : a 16 = i*2^b := by simp [a,put]
  obtain ⟨u,v,ku,kv,hv,eu⟩ := fill_spec h hm (hr.keep ka) (by unfold rawBase; omega)
    (by unfold rawBase; omega) h10 h16 true
  have hn := h.hn
  have hp := grid_fit h (Nat.le_of_lt hi)
  have h0 := hr.1
  have h6 := hr.2.2.2.1
  refine ⟨u,v,ka.chain ku,kv,hv,(Exec.seq (assign (z := rawBase A.length) ?_)
    (.seq (assign (z := i*2^b) ?_) eu)).le (by omega)⟩
  all_goals unfold cap; try unfold rawBase
  all_goals msimp <;> omega

theorem pmax {n g b L} (h : Linear.Scale n g b L) :
    stride (2^g) L * L ≤ 6*n := by
  have he := Nat.div_mul_le_self (2*2^g) L
  have hs := h.small
  unfold stride Unary.blocks
  rw [Nat.succ_mul]
  omega

def markAt := R 12 + W (K 32 * R 0 + R 12)
def mark := set 12 (R 12 + K 1)
def checkMark :=
  cond (R 12) (R 5)
    (cond markAt (R 9) (cond (R 9) markAt mark skip) skip) skip

def logRank := write (K 36 * R 0 + R 9) (R 12)
def rankStep := logRank ;;ₘ checkMark ;;ₘ set 9 (R 9 + K 1)
def ranks :=
  set 9 (K 0) ;;ₘ set 12 (K 0) ;;ₘ
    loop (R 9) (R 7 * R 4) rankStep ;;ₘ logRank

end RangeMode.Concrete
