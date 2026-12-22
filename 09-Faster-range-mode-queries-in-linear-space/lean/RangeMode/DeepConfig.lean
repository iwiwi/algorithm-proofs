module

public import RangeMode.DeepColumns

@[expose] public section

namespace RangeMode.Deep
open Probe Packed Thin Fringe

structure Config where
  frame : Frame
  B : Nat
  F : Nat
  a : Nat
  b : Nat
  f_pow : F = 2^a
  b_pow : B = 2^b
  cover : frame.Q*B = frame.p.D*F
  scope : frame.Q*B ≤ 2^frame.p.l
  wide : 2*frame.M ≤ frame.R
  tabs : frame.p.t ∣ frame.Q
  enabled : frame.Enabled
  room : 2*a+1 ≤ B

namespace Config

def D (z : Config) := z.frame.p.D
def Q (z : Config) := z.frame.Q

theorem bp (z : Config) : 0 < z.B := z.b_pow ▸ Nat.pow_pos (by decide)
theorem fp (z : Config) : 0 < z.F := z.f_pow ▸ Nat.pow_pos (by decide)
theorem dp (z : Config) : 0 < z.D := z.enabled.pos

def coords (z : Config) (A : List Nat) := heavy A z.F A
def keyAt (z : Config) (A : List Nat) : Keys := fun k => (z.coords A)[k]?.getD 0
def matrix (z : Config) (A : List Nat) : Prefixes :=
  fun k i => Packed.entry (z.coords A) (A.take (i*z.B)) k

theorem length_coords {z : Config} {A : List Nat} (hn : A.length < z.Q*z.B) :
    (z.coords A).length < z.D :=
  Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt (heavy_size A z.F) (z.cover ▸ hn))

theorem actual_score {z : Config} {A : List Nat} {i j : Nat} (hij : i ≤ j) (k : Nat) :
    score (z.matrix A) i j k = Packed.entry (z.coords A) (slice A (i*z.B) (j*z.B)) k := by
  rw [score,matrix,matrix,entry_diff _ A _ (Nat.mul_le_mul_right z.B hij),Nat.add_sub_cancel_left]

theorem counts_actual {z : Config} {A : List Nat} (hn : A.length < z.Q*z.B) :
    z.frame.Profiles z.B (z.matrix A) := by
  have hn1 := Nat.lt_of_lt_of_le hn z.scope
  have hs := Nat.le_of_lt (length_coords hn)
  have hm : ∀ xs : List Nat, total z.D (Packed.entry (z.coords A) xs) ≤ xs.length := by
    intro xs
    rw [entries xs hs]
    exact mass_upper _ _ (heavy_spec A z.F A).1
  refine ⟨⟨z.wide,?_,?_⟩,?_,?_,?_,?_⟩
  · intro k _ i j hij
    unfold matrix
    rw [entry_diff _ A _ (Nat.mul_le_mul_right z.B hij)]
    omega
  · intro k hk i
    apply Nat.lt_of_le_of_lt _ hn1
    apply Nat.le_trans (one_term hk (Packed.entry (z.coords A) (A.take (i*z.B))))
    apply Nat.le_trans (hm _)
    rw [List.length_take]; omega
  · intro i j hij
    apply Nat.le_trans _ (Nat.le_trans (hm (slice A (i*z.B) (j*z.B))) (by
      rw [slice,List.length_take,Nat.sub_mul]; omega))
    exact total_le fun k _ => Nat.le_of_eq (actual_score hij k)
  · apply Nat.le_trans (hm (A.take (z.Q*z.B)))
    rw [List.length_take]; exact Nat.min_le_left _ _
  · intro k i hi
    have hl := Nat.le_trans (Nat.le_of_lt hn) (Nat.mul_le_mul_right z.B hi)
    change A.length < z.frame.Q*z.B at hn
    rw [matrix,matrix,List.take_of_length_le hl,List.take_of_length_le (Nat.le_of_lt hn)]
  · intro k i hk
    have hu : (z.coords A)[k]? = none := List.getElem?_eq_none (Nat.le_trans hs hk)
    simp only [matrix,Packed.entry,hu]

theorem cap_high {z : Config} {A : List Nat} (hn : A.length < z.Q*z.B)
    {i j k : Nat} (hij : i ≤ j) (hk : z.frame.Wins (z.matrix A) i j k) :
    let f := score (z.matrix A) i j k
    f ≤ freq A (i*z.B) (j*z.B) (z.keyAt A k) ∧
      max (min z.F (peak A (i*z.B) (j*z.B))) f = peak A (i*z.B) (j*z.B) := by
  let f := score (z.matrix A) i j k
  have he : f ≤ freq A (i*z.B) (j*z.B) (z.keyAt A k) := by
    unfold f
    rw [actual_score hij]
    unfold Packed.entry keyAt
    cases (z.coords A)[k]? <;> simp [freq]
  have hu := Nat.le_trans he (upper _ _ _ _)
  refine ⟨he,?_⟩
  change max _ f = _
  by_cases h : z.F < peak A (i*z.B) (j*z.B)
  · let x := topKey A (i*z.B) (j*z.B)
    have hx : z.F < A.count x := Nat.lt_of_lt_of_le h (slice_count_bound _ _ x)
    have hx' : x ∈ A := List.count_pos_iff.mp (by omega)
    have hm : x ∈ z.coords A := ((heavy_spec A z.F A).2 x).mpr ⟨hx',hx⟩
    obtain ⟨j',hj',hv⟩ := List.mem_iff_getElem.mp hm
    have hw := hk.2 _ (Nat.lt_trans hj' (length_coords hn))
    rw [actual_score hij,Packed.entry,List.getElem?_eq_getElem hj',hv] at hw
    change peak A (i*z.B) (j*z.B) ≤ f at hw
    omega
  · omega

end Config

end RangeMode.Deep
