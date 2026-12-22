module

public import RangeMode.CrossIntervals

@[expose] public section

namespace RangeMode.Cross
open Probe Packed Thin Digits Deep

namespace Spec
open Fringe

def valAt (s : Spec) (A : List Nat) (i j : Nat) := freq A (i*s.B) (j*s.B)
def top (s : Spec) (A : List Nat) (i j : Nat) := peak A (i*s.B) (j*s.B)
def side (s : Spec) (A : List Nat) (i j : Nat) :=
  max (s.top A (s.hi i) j) (s.top A i (s.lo j))
def target (s : Spec) (F : Nat) (A : List Nat) : Targets := fun i j => min F (s.side A i j)

theorem side_le (s : Spec) (A : List Nat) (i j : Nat) : s.side A i j ≤ s.top A i j :=
  Nat.max_le.mpr
    ⟨Contour.peak_left A (Nat.mul_le_mul_right _ (Nat.le_of_lt (s.cuts i).2)) _,
      peak_mono A _ (Nat.mul_le_mul_right _ (s.cuts j).1)⟩

theorem value_bound (s : Spec) (A : List Nat) (i j k : Nat) :
    mult A (s.cut A i j) k ≤ s.valAt A i j (value A k) := by
  unfold mult Packed.entry value
  cases (keys A)[k]? with
  | none => exact Nat.zero_le _
  | some x => exact Nat.le_refl _

theorem mult_top (s : Spec) (A : List Nat) (i j k : Nat) :
    mult A (s.cut A i j) k ≤ s.top A i j :=
  Nat.le_trans (s.value_bound A i j k) (upper A _ _ _)

theorem cross {s : Spec} {i j : Nat} (hij : i ≤ j) (A : List Nat) (k : Nat) :
    mult A (s.cut A i j) k ≤ s.side A i j + mult A (s.portion A (i/s.w)) k ∧
    mult A (s.cut A i j) k ≤ s.side A i j + mult A (s.portion A (j/s.w)) k := by
  have hx (a : Nat) : s.prefixAt A (s.hi a) k =
      s.prefixAt A (s.lo a) k+mult A (s.portion A (a/s.w)) k := s.prefix_end A _ k
  have he := s.prefix_diff A hij k
  have hh := Nat.le_trans (s.mult_top A (s.hi i) j k)
    (show s.top A (s.hi i) j ≤ s.side A i j from Nat.le_max_left _ _)
  have hv := Nat.le_trans (s.mult_top A i (s.lo j) k)
    (show s.top A i (s.lo j) ≤ s.side A i j from Nat.le_max_right _ _)
  constructor
  · have := hx i
    have := s.prefix_mono A (s.cuts i).1 k
    by_cases h : s.hi i ≤ j
    · have := s.prefix_diff A h k; omega
    · have := s.prefix_mono A (by omega : j ≤ s.hi i) k; omega
  · have := hx j
    have := s.prefix_mono A (Nat.le_of_lt (s.cuts j).2) k
    by_cases h : i ≤ s.lo j
    · have := s.prefix_diff A h k; omega
    · have := s.prefix_mono A (by omega : s.lo j ≤ i) k; omega

theorem proper {s : Spec} {i j : Nat} (hij : i ≤ j) (A : List Nat) :
    s.Test (s.side A i j) (s.rowsOf A i) (s.rowsOf A j) (s.valAt A i j) := by
  constructor
  · intro u hu v hv
    rw [row_eq hu,row_eq hv]
    dsimp only [readout,Fits]
    split
    · rename_i h
      rw [← h,s.prefix_diff A hij,Nat.add_sub_cancel_left]
      exact s.value_bound A i j _
    · exact Nat.zero_le _
  · intro u hu v hv
    rw [row_eq hu,row_eq hv]
    simp only [Bool.or_eq_true,decide_eq_true_eq,readout]
    intro h
    split
    · rename_i he
      rw [← he,s.prefix_diff A hij,Nat.add_sub_cancel_left]
      have := (s.cross hij A (s.localId A i u)).1
      omega
    · exact Nat.zero_le _

/-- Strictly improving a one-sided peak forces membership of both
sorted sets, even for a query inside just one coarse block. -/
theorem found {s : Spec} {i j : Nat} {A : List Nat} (hij : i ≤ j)
    (h : s.side A i j < s.top A i j) :
    ∃ u < s.m, ∃ v < s.m,
      (readout (s.rowsOf A i u) (s.rowsOf A j v)).freq = s.top A i j := by
  let x := topKey A (i*s.B) (j*s.B)
  have hp : 0 < s.top A i j := by omega
  have ha : 0 < A.count x := Nat.lt_of_lt_of_le hp (slice_count_bound _ _ x)
  have hx : x ∈ keys A := ((heavy_spec A 0 A).2 x).mpr ⟨List.count_pos_iff.mp ha,ha⟩
  obtain ⟨k,hk,he⟩ := List.mem_iff_getElem.mp hx
  have hv : mult A (s.cut A i j) k = s.top A i j := by
    rw [mult,Packed.entry,List.getElem?_eq_getElem hk,he]; rfl
  have hh := s.cross hij A k
  obtain ⟨u,hu,hl⟩ := locate (by omega : 0 < mult A (s.portion A (i/s.w)) k)
  obtain ⟨v,hv',hr⟩ := locate (by omega : 0 < mult A (s.portion A (j/s.w)) k)
  have hu' := Nat.lt_of_lt_of_le hu (s.portion_le A _)
  have hw := Nat.lt_of_lt_of_le hv' (s.portion_le A _)
  refine ⟨u,hu',v,hw,?_⟩
  rw [row_eq hu',row_eq hw]
  simp only [localId,hl,hr,readout,ite_true,s.prefix_diff A hij,Nat.add_sub_cancel_left,hv]

end Spec

end RangeMode.Cross
