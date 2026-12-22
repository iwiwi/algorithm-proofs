module

public import RangeMode.ConcreteChunk

@[expose] public section

namespace RangeMode.Concrete
open RAM Machine Machine.Cmd Fringe

theorem pack_spec {n g b L} (h : Linear.Scale n g b L)
    {m : Tape} {f : Nat → Nat} (hm : RankRow n (2^g) L f m)
    {d} (hd : d < stride (2^g) L)
    {r : Tape} (hr : Params n g b L r) (h9 : r 9 = d) :
    ∃ u, Keep 10 r u ∧ u 11 = Unary.chunk (2^g) f L (d*L) ∧
      Exec (cap n) packChunk r m u m (3+3*L) := by
  let v := put (put r 10 ((d+1)*L)) 11 0
  have kv : Keep 10 r v := ((Keep.self _ _).edit 10 _).edit 11 _
  have hv : v 10 = d*L+L := by simp [v,put,Nat.succ_mul]
  have hv' : v 11 = Unary.chunk (2^g) f 0 (d*L+L) := by simp [v,put,Unary.chunk]
  obtain ⟨u,ku,hu,eu⟩ := chunk_loop h hm hd (hr.keep kv) ((kv.eq 9).trans h9) hv hv'
    (Nat.zero_add _)
  have hx := pmax h
  have hn := h.hn
  have h4 := hr.2.1
  have hp := Nat.mul_le_mul_right L (show d+1 ≤ stride (2^g) L from hd)
  have ht := Nat.le_mul_of_pos_right (d+1) h.hl
  refine ⟨u,kv.chain ku,hu,(Exec.seq (assign (z := (d+1)*L) ?_)
    (.seq (assign (z := 0) ?_) eu)).le (by omega)⟩
  all_goals unfold cap; msimp <;> omega

def storeChunk :=
  write (K 9 * R 0 + R 8 * R 7 + R 9) (readRank (R 9 * R 4)) ;;ₘ
  write (K 17 * R 0 + R 8 * R 7 + R 9) (R 11)

def chunkStep := packChunk ;;ₘ storeChunk ;;ₘ set 9 (R 9 + K 1)
def commitRow := set 9 (K 0) ;;ₘ loop (R 9) (R 7) chunkStep

def chunkMem (m : Tape) (n t a x : Nat) := put (put m (9*n+t) a) (17*n+t) x

theorem storeChunk_spec {n g b L} (h : Linear.Scale n g b L)
    {m : Tape} {f : Nat → Nat} (hm : RankRow n (2^g) L f m)
    {i d} (hi : i < 2^g) (hd : d < stride (2^g) L)
    {r : Tape} (hr : Params n g b L r) (h8 : r 8 = i) (h9 : r 9 = d) :
    Exec (cap n) storeChunk r m r
      (chunkMem m n (i*stride (2^g) L+d) (Unary.rank (2^g) f (d*L)) (r 11)) 2 := by
  have hn := h.hn
  have hf := stride_fit h
  have hp := pair_lt hi hd
  have hb := pmax h
  have ht := Nat.mul_le_mul_right L (Nat.le_of_lt hd)
  have he : m (36*n+d*L) = Unary.rank (2^g) f (d*L) := hm _ (by omega)
  obtain ⟨h0,h4,_,_,h7⟩ := hr
  unfold storeChunk readRank
  unfold chunkMem
  rw [← Nat.add_assoc,← Nat.add_assoc]
  refine .seq (store (i := 9*n+i*stride (2^g) L+d) (z := Unary.rank (2^g) f (d*L)) ?_)
    (store ?_)
  all_goals unfold cap; msimp <;> omega

end RangeMode.Concrete
