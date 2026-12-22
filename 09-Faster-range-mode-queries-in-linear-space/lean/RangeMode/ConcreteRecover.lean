module

public import RangeMode.ConcreteFind
public import RangeMode.ConcreteHigh

@[expose] public section

namespace RangeMode.Concrete
open RAM Machine Machine.Cmd Fringe

def regain :=
  (set 12 (K 0) ;;ₘ set 13 (R 15 - K 1)) ;;ₘ
  bounds (R 18 - R 6) (R 18) (R 10) ;;ₘ scanLoop false

theorem regain_spec {A : List Nat} {m : Tape} {g b L i j k F}
    (h : Linear.Scale A.length g b L) (hm : Positions.Correct A (occ A.length m))
    {r : Tape} (ha : Aligned A.length g b L i j r)
    (h15 : r 15 = F) (h18 : r 18 = k*2^b)
    (hp : 0 < F) (hf : peak A (i*2^b) (j*2^b) = F)
    (hik : i < k) (hk : k ≤ j) (hr : j*2^b ≤ A.length)
    (hc : F ≤ Interior.raw A g b i k) (hz : ∀ z, z < k → Interior.raw A g b i z < F) :
    ∃ u, ∃ w : Best, Keep 12 r u ∧ Holds w u ∧ Opt A (i*2^b) (j*2^b) w ∧
      Exec (cap A.length) regain r m u m (73+84*2^b) := by
  let x := (k-1)*2^b
  let y := k*2^b
  let q := i*2^b
  let start : Best := ⟨0,F-1⟩
  let v := update r start
  have hx : x+2^b = y := by rw [← Nat.succ_mul,show (k-1).succ = k by omega]
  have hb0 : 0 < 2^b := Nat.pow_pos (by decide)
  have hq : q ≤ x := Nat.mul_le_mul_right _ (by omega)
  have hy : y ≤ A.length := Nat.le_trans (Nat.mul_le_mul_right _ hk) hr
  have hb : F ≤ A.length := by rw [← hf]; exact freq_bounded A _ _ _
  have hv : Holds start v := (updated r start).2
  have hv0 : v 0 = A.length := ha.basic.1
  obtain ⟨u,ku,hu,eu⟩ := back_scan hm hq (show x ≤ y by omega) hy (loaded hv0 hv)
    (by dsimp [start]; omega)
  have kr := (updated r start).1.chain ((load_keep v x y q).chain ku)
  let w := Interior.restore (occ A.length m) A.length b i k F
  obtain ⟨ow,tw⟩ := Interior.restore_spec hm hr hp hf hk hc hz
  change w.time ≤ 68+84*2^b at tw
  have hn := h.hn
  have h10 : r 10 = q := ha.start
  have h6 := ha.basic.2.2.2.1
  have he : r 18 = y := h18
  have es : Exec (cap A.length) (set 12 (K 0) ;;ₘ set 13 (R 15 - K 1)) r m v m 2 := by
    refine .seq (assign (z := 0) ?_) (assign (z := F-1) ?_)
    all_goals unfold cap; msimp <;> omega
  have eg : Exec (cap A.length) (bounds (R 18 - R 6) (R 18) (R 10))
      v m (loadBounds v x y q) m 3 := by
    refine .seq (assign (z := x) ?_) (.seq (assign (z := y) ?_) (assign (z := q) ?_))
    all_goals unfold cap; dsimp [v,update]; msimp <;> omega
  refine ⟨u,w.val,kr,hu,ow,?_⟩
  have hx' := es.seq (eg.seq eu)
  change Exec _ _ _ _ _ _ (2+(3+w.time)) at hx'
  exact hx'.le (by omega)

end RangeMode.Concrete
