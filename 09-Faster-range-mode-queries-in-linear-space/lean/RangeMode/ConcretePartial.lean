module

public import RangeMode.ConcretePack

@[expose] public section

namespace RangeMode.Concrete
open RAM Machine Machine.Cmd Fringe

structure Placed (A : List Nat) (g b L : Nat) (m : Tape) (t : Nat) : Prop where
  pos : Positions.Correct A (occ A.length m)
  heavy : Prefix A (2^g) (2^b) m
  prior : ∀ i d, d < stride (2^g) L → i*stride (2^g) L+d < t →
    m (9*A.length+i*stride (2^g) L+d) = Unary.rank (2^g) (Interior.raw A g b i) (d*L) ∧
    m (17*A.length+i*stride (2^g) L+d) = Unary.chunk (2^g) (Interior.raw A g b i) L (d*L)

theorem Placed.finish {A g b L m} (h : Placed A g b L m (2^g*stride (2^g) L)) :
    Index A g b L m :=
  ⟨h.pos,h.heavy,fun i d hi hd => (h.prior i d hd (pair_lt hi hd)).1,
    fun i d hi hd => (h.prior i d hd (pair_lt hi hd)).2⟩

theorem Placed.keep {A g b L m t} (h : Linear.Scale A.length g b L)
    (hp : Placed A g b L m t) (ht : t ≤ 6*A.length)
    {v} (hk : Keep (rawBase A.length) m v) :
    Placed A g b L v t := by
  unfold rawBase at hk
  refine ⟨pos_keep hp.pos hk (by omega),prefix_keep hp.heavy h.small.2.1
    (by rw [h.product]; exact h.high) (hk.short (by omega)),?_⟩
  intro i d hd hb
  rw [hk _ (by omega),hk _ (by omega)]
  exact hp.prior i d hd hb

theorem RankRow.after {n s L f m t a x} (h : RankRow n s L f m) (ht : t < 6*n) :
    RankRow n s L f (chunkMem m n t a x) := by
  intro p hp
  have he := h p hp
  unfold rankBase at he ⊢
  simp (disch := omega) only [chunkMem,put,ite_eq_right,he]

theorem Placed.step {A g b L m} (h : Linear.Scale A.length g b L)
    {i d} (hi : i < 2^g) (hd : d < stride (2^g) L)
    (hp : Placed A g b L m (i*stride (2^g) L+d)) :
    let t := i*stride (2^g) L+d
    let f := Interior.raw A g b i
    Placed A g b L (chunkMem m A.length t (Unary.rank (2^g) f (d*L))
      (Unary.chunk (2^g) f L (d*L))) (t+1) := by
  let t := i*stride (2^g) L+d
  have ht : t < 6*A.length := Nat.lt_of_lt_of_le (pair_lt hi hd) (stride_fit h)
  let v := chunkMem m A.length t (Unary.rank (2^g) (Interior.raw A g b i) (d*L))
      (Unary.chunk (2^g) (Interior.raw A g b i) L (d*L))
  have hv : Keep (9*A.length) m v :=
    ((Keep.self _ _).edit _ _ (Nat.le_add_right _ _)).edit _ _ (by omega)
  refine ⟨pos_keep hp.pos hv (by omega),
    prefix_keep hp.heavy h.small.2.1 (by rw [h.product]; exact h.high) hv,?_⟩
  intro j e he he'
  change j*stride (2^g) L+e < t+1 at he'
  by_cases hh : j*stride (2^g) L+e = t
  · have hji : j = i := by
      rcases Nat.lt_trichotomy j i with h' | h' | h'
      · have hb := pair_lt h' he; dsimp [t] at hh; omega
      · exact h'
      · have hb := pair_lt h' hd; dsimp [t] at hh; omega
    subst j
    have hed : e = d := by dsimp [t] at hh; omega
    subst e
    dsimp [t] at ht
    simp (disch := omega) only [chunkMem,put,ite_eq_right,ite_eq_left,and_self]
  · have heq := hp.prior j e he (show j*stride (2^g) L+e < t by omega)
    dsimp [t] at ht hh he'
    simp (disch := omega) only [chunkMem,put,ite_eq_right,heq.1,heq.2,and_self]

end RangeMode.Concrete
