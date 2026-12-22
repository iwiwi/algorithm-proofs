module

public import RangeMode.ConcretePop
public import RangeMode.ConcreteHeavy

@[expose] public section

namespace RangeMode.Concrete
open RAM Machine Machine.Cmd Fringe

def bitLoad (j : Nat) := W (K j * R 0 + R 8 * R 7 + R 18 / R 4)

def decode :=
  set 19 (bitLoad 9) ;;ₘ set 20 (bitLoad 17) ;;ₘ set 21 (R 18 % R 4) ;;ₘ countBits

theorem decode_spec {A : List Nat} {m : Tape} {g b L i j p}
    (h : Linear.Scale A.length g b L) (hm : Packed A g b L m)
    (hi : i < 2^g) {r : Tape} (ha : Aligned A.length g b L i j r)
    (hr : r 18 = p) (hp : p ≤ 2*2^g) :
    ∃ u, Keep 19 r u ∧ u 19 = Unary.rank (2^g) (Interior.raw A g b i) p ∧
      Exec (cap A.length) decode r m u m (4+4*L) := by
  let f := Interior.raw A g b i
  let d := p/L
  let a := Unary.rank (2^g) f (d*L)
  let x := Unary.chunk (2^g) f L (d*L)
  let v := put (put (put r 19 a) 20 x) 21 (p%L)
  have kv : Keep 19 r v := (((Keep.self r 19).edit 19 _).edit 20 _).edit 21 _
  have hd : d < stride (2^g) L := Nat.lt_succ_of_le (Nat.div_le_div_right hp)
  have hf := stride_fit h
  have hpair := pair_lt hi hd
  have hd' := Nat.le_trans (Nat.le_add_right (i*stride (2^g) L) d) (Nat.le_of_lt hpair)
  have hn := h.hn
  have hs := h.small
  have hc := h.high
  have ha' : a ≤ 2^g+1 := (Unary.rank_bounds _ _ _).2
  have hx : x ≤ 2*A.length := Nat.le_trans (Nat.le_of_lt (Unary.chunk_lt _ _ _ _)) hc
  have hk := Nat.mod_lt p h.hl
  have h1 : m (9*A.length+i*stride (2^g) L+d) = a := hm.rank _ _ hi hd
  have h2 : m (17*A.length+i*stride (2^g) L+d) = x := hm.data _ _ hi hd
  obtain ⟨⟨z,w,_,_,s⟩,l,_,_,_⟩ := ha
  obtain ⟨u,ku,hu,eu⟩ := countBits_spec (m := m) (r := v) (a := a) (k := p%L)
    hn hx (by omega) (by simp [v,put]) (by simp [v,put]) (by simp [v,put])
  refine ⟨u,kv.chain ku,?_,?_⟩
  · have he := Unary.pop_rank (2^g) f (Nat.le_of_lt hk) (d*L)
    rw [show d*L+p%L = p by rw [Nat.mul_comm]; exact Nat.div_add_mod _ _] at he
    exact hu.trans he
  · unfold decode bitLoad
    refine (Exec.seq (assign (z := a) ?_)
      (.seq (assign (z := x) ?_) (.seq (assign (z := p%L) ?_) eu))).le (by omega)
    all_goals unfold cap; dsimp only [d] at h1 h2; msimp <;> omega

end RangeMode.Concrete
