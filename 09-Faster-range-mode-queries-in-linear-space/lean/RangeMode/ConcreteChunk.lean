module

public import RangeMode.ConcreteRanks

@[expose] public section

namespace RangeMode.Concrete
open RAM Machine Machine.Cmd Fringe

def readRank (e : Exp) := W (K 36 * R 0 + e)

def prepend :=
  set 10 (R 10 - K 1) ;;ₘ
  set 11 ((readRank (R 10 + K 1) - readRank (R 10)) + K 2 * R 11)

def chunkLoop := loop (R 9 * R 4) (R 10) prepend

def packChunk :=
  set 10 ((R 9 + K 1) * R 4) ;;ₘ set 11 (K 0) ;;ₘ chunkLoop

theorem prepend_spec {n g b L} (h : Linear.Scale n g b L)
    {m : Tape} {f : Nat → Nat} (hm : RankRow n (2^g) L f m)
    {r : Tape} {p k : Nat} (h0 : r 0 = n)
    (h10 : r 10 = p+1) (h11 : r 11 = Unary.chunk (2^g) f k (p+1))
    (hk : k < L) (hp : p < stride (2^g) L * L) :
    Exec (cap n) prepend r m
      (put (put r 10 p) 11 (Unary.chunk (2^g) f (k+1) p)) m 2 := by
  have hx := pmax h
  have hn := h.hn
  have hg := h.high
  have h1 : m (36*n+p) = Unary.rank (2^g) f p := hm p (by omega)
  have h2 : m (36*n+(p+1)) = Unary.rank (2^g) f (p+1) := hm (p+1) (by omega)
  have hu := Unary.rank_step (2^g) f p
  have hc := Nat.lt_of_lt_of_le (Unary.chunk_lt (2^g) f k (p+1))
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_lt hk))
  rw [Unary.chunk]
  unfold prepend readRank
  refine .seq (assign (z := p) ?_) (assign ?_)
  all_goals unfold cap; msimp <;> omega

theorem chunk_loop {n g b L} (h : Linear.Scale n g b L)
    {m : Tape} {f : Nat → Nat} (hm : RankRow n (2^g) L f m)
    {d} (hd : d < stride (2^g) L)
    {r : Tape} {k rem : Nat} (hr : Params n g b L r)
    (h9 : r 9 = d) (h10 : r 10 = d*L+rem) (h11 : r 11 = Unary.chunk (2^g) f k (d*L+rem))
    (hk : k+rem = L) :
    ∃ u, Keep 10 r u ∧ u 11 = Unary.chunk (2^g) f L (d*L) ∧
      Exec (cap n) chunkLoop r m u m (1+3*rem) := by
  have hx := pmax h
  have hn := h.hn
  have hp := Nat.mul_le_mul_right L (show d+1 ≤ stride (2^g) L from hd)
  rw [Nat.succ_mul] at hp
  induction rem generalizing k r with
  | zero =>
    have h4 := hr.2.1
    have he : k = L := by omega
    rw [he] at h11
    exact ⟨r,Keep.self _ _,h11,last (by unfold cap; msimp <;> omega)⟩
  | succ rem ih =>
    have h4 := hr.2.1
    let p := d*L+rem
    rw [← Nat.add_assoc] at h10 h11
    have ev := prepend_spec h hm hr.1 h10 h11 (by omega) (by omega)
    let v := put (put r 10 p) 11 (Unary.chunk (2^g) f (k+1) p)
    have kv : Keep 10 r v := ((Keep.self _ _).edit 10 _).edit 11 _
    have hv : v 10 = p := by simp [v,put]
    have hv' : v 11 = Unary.chunk (2^g) f (k+1) p := by simp [v,put]
    obtain ⟨u,ku,hu,eu⟩ := ih (hr.keep kv) ((kv.eq 9).trans h9) hv hv' (by omega)
    refine ⟨u,kv.chain ku,hu,(again ?_ ev eu).le (by omega)⟩
    unfold cap; msimp <;> omega

end RangeMode.Concrete
