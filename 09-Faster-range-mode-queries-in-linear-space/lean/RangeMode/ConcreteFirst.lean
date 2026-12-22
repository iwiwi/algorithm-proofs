module

public import RangeMode.ConcreteSearch

@[expose] public section

namespace RangeMode.Concrete
open RAM Machine Machine.Cmd Fringe

def lookup := set 15 (R 9 + K 1) ;;ₘ search true ;;ₘ set 14 (R 16 - R 9)

def first := set 15 (R 14) ;;ₘ search false ;;ₘ set 18 ((R 16 + K 1 - R 15) * R 6)

theorem binary_index {s L j g} {f : Nat → Nat} (he : s = 2^g)
    (hw : 0 < L) (hf : Unary.Row s f) (hj : j ≤ s) :
    (Search.boundary (Unary.passed s L (Unary.write s L f) true (j+1)) (g+2) 0).val =
      j + f j := by
  let test := Unary.passed s L (Unary.write s L f) true (j+1)
  have h : ∀ p, (test p).val = true ↔ j + f j < p :=
    Unary.passed_one hw (fun _ _ => rfl) hf hj
  have hl : (test 0).val = false := by
    have h0 := h 0
    simp at h0
    exact h0
  have hu := (h (0+2^(g+2))).mpr (by
    have hb := hf.small j hj
    have hr := Unary.reach g
    omega)
  obtain ⟨_,_,ha,hb⟩ := Search.boundary_spec hl hu
  have hn := (h _).mp hb
  have ht := h (Search.boundary test (g+2) 0).val
  rw [ha] at ht
  simp only [Bool.false_eq_true,false_iff] at ht
  change (Search.boundary test (g+2) 0).val = _
  omega

theorem lookup_spec {A : List Nat} {m : Tape} {g b L i j}
    (h : Linear.Scale A.length g b L) (hm : Packed A g b L m)
    (hi : i < 2^g) (hj : j < 2^g)
    {r : Tape} (ha : Aligned A.length g b L i j r) :
    ∃ u, Keep 14 r u ∧ u 14 = Interior.raw A g b i j ∧
      Exec (cap A.length) lookup r m u m (2+Unary.selectTime g L) := by
  let f := Interior.raw A g b i
  let v := put r 15 (j+1)
  have kv : Keep 14 r v := (Keep.self r _).edit 15 _
  have hv : v 15 = j+1 := by simp [v,put]
  obtain ⟨a,ka,ea,pa⟩ := search_spec h hm hi true (ha.keep kv) hv
  have e : a 16 = j + f j :=
    ea.trans (binary_index rfl h.hl (Interior.raw_row A g b i) (Nat.le_of_lt hj))
  have k := kv.chain ka
  have hj' := ha.right
  have ha' := (k.eq 9).trans hj'
  have hn := h.hn
  have hs := h.small
  have hf : f j ≤ 2^g := (Interior.raw_row A g b i).small j (Nat.le_of_lt hj)
  refine ⟨put a 14 (f j),k.edit 14 _,by simp [put,f],
    (Exec.seq (assign (z := j+1) ?_) (pa.seq (assign ?_))).le (by omega)⟩
  all_goals unfold cap; msimp <;> omega

end RangeMode.Concrete
