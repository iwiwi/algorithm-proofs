module

public import RangeMode.ConcreteFirst

@[expose] public section

namespace RangeMode.Concrete
open RAM Machine Machine.Cmd Fringe

theorem first_spec {A : List Nat} {m : Tape} {g b L i j F}
    (h : Linear.Scale A.length g b L) (hm : Packed A g b L m)
    (hi : i < 2^g) (hj : j < 2^g)
    {r : Tape} (ha : Aligned A.length g b L i j r)
    (hr : r 14 = F) (hf : F = Interior.raw A g b i j) (hp : 0 < F) :
    ∃ u k, Keep 14 r u ∧ u 15 = F ∧ u 18 = k*2^b ∧
      i < k ∧ k ≤ j ∧ F ≤ Interior.raw A g b i k ∧ (∀ z, z < k → Interior.raw A g b i z < F) ∧
      Exec (cap A.length) first r m u m (2+Unary.selectTime g L) := by
  let v := put r 15 F
  have kv : Keep 14 r v := (Keep.self r _).edit 15 _
  have hv : v 15 = F := by simp [v,put]
  obtain ⟨a,ka,ea,pa⟩ := search_spec h hm hi false (ha.keep kv) hv
  let k := (Unary.first g L (rowMem A g b i L) F).val
  have he : k = a 16 + 1 - F := by rw [ea]; rfl
  have hh := Unary.first_spec (mem := rowMem A g b i L) h.hl (fun _ _ => rfl)
    (Interior.raw_row A g b i) (Nat.le_of_lt hj) hp (Nat.le_of_eq hf)
  change k ≤ j ∧ F ≤ Interior.raw A g b i k ∧ (∀ z, z < k → Interior.raw A g b i z < F) at hh
  obtain ⟨hk,hc,hz⟩ := hh
  have hik : i < k := by
    apply Nat.lt_of_not_ge
    intro hki
    rw [Interior.raw,empty_peak A (Nat.mul_le_mul_right _ hki)] at hc
    omega
  have kr := kv.chain ka
  have ha' := (ka.eq 15).trans hv
  have hb := (kr.eq 6).trans ha.basic.2.2.2.1
  have hn := h.hn
  have hs := h.small
  have hf' : F ≤ 2^g := by rw [hf]; exact Nat.min_le_left _ _
  have ht := grid_fit h (show k ≤ 2^g by omega)
  refine ⟨put a 18 (k*2^b),k,kr.edit 18 _,ha',by simp [put],hik,hk,hc,hz,
    (Exec.seq (assign (e := R 14) (z := F) ⟨trivial,hr⟩) (pa.seq (assign ?_))).le (by omega)⟩
  unfold cap
  rw [he] at ht
  clear ea hf
  msimp <;> omega

end RangeMode.Concrete
