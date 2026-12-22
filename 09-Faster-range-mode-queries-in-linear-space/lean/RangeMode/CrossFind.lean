module

public import RangeMode.CrossLines

@[expose] public section

namespace RangeMode.Cross
open Probe Packed Thin Digits Deep

namespace Grid
open Fringe

theorem group_lt {p : Grid} {i : Nat} (hi : i < p.Q) :
    i/p.s.w < p.groups := (Nat.div_lt_iff_lt_mul p.s.hw).mpr hi

def misses (p : Grid) (m : Mem) (i j f : Nat) : Work Bool :=
  ⟨if f = 0 then false else if p.F < f then true
    else if i < p.dest m true f (j/p.s.w) then false
    else if i/p.s.w+1 < p.groups then decide (j < p.dest m false f (i/p.s.w+1))
    else true,512⟩

def binary (p : Grid) (m : Mem) (i j : Nat) := Search.boundary (p.misses m i j) (p.a+1) 0

theorem absent {p : Grid} {A : List Nat} {m : Mem} {i j f : Nat}
    (hm : Agrees p.cells m (p.memory A)) (hi : i < p.Q) (hj : j < p.Q) :
    (p.misses m i j f).val = decide (p.s.target p.F A i j < f) := by
  simp only [misses,Spec.target,Spec.side,Spec.lo,Spec.hi]
  split
  · rename_i h; simp [h]
  split
  · rename_i h; exact (decide_eq_true (by omega)).symm
  rename_i h0 hf
  have hp : 0 < f := by omega
  have hu : f ≤ p.F := by omega
  rw [dest_ok hm (group_lt hj) hp hu]
  have hi' := last_ok (f := f) (g := j/p.s.w) (A := A) hi
  split
  · exact (decide_eq_false (by omega)).symm
  split
  · rename_i hg
    rw [dest_ok hm hg hp hu]
    have he := first_ok (g := i/p.s.w+1) (f := f) (A := A) hj
    exact decide_eq_decide.mpr (by omega)
  · rename_i hg
    have hl : p.Q ≤ (i/p.s.w+1)*p.s.w := Nat.mul_le_mul_right _ (by omega)
    have he : p.s.top A ((i/p.s.w+1)*p.s.w) j = 0 :=
      empty_peak A (Nat.mul_le_mul_right _ (by omega))
    exact (decide_eq_true (by omega)).symm

theorem binary_ok {p : Grid} {A : List Nat} {m : Mem} {i j : Nat}
    (hm : Agrees p.cells m (p.memory A)) (hi : i < p.Q) (hj : j < p.Q) :
    (p.binary m i j).val = p.s.target p.F A i j := by
  have h (f : Nat) := absent (f := f) hm hi hj
  have hh : p.s.target p.F A i j ≤ p.F := Nat.min_le_left _ _
  have he : p.s.target p.F A i j < 0+2^(p.a+1) := by
    rw [Nat.pow_succ,← p.hF]
    have hp : 0 < p.F := p.hF ▸ Nat.pow_pos (by decide); omega
  obtain ⟨_,_,hl,hu⟩ := Search.boundary_spec (test := p.misses m i j)
    (lo := 0) (h := p.a+1) (by rw [h]; simp) (by rw [h,decide_eq_true he])
  rw [h,decide_eq_false_iff_not] at hl
  rw [h,decide_eq_true_eq] at hu
  unfold binary; omega

theorem binary_cost (p : Grid) (hr : 2*p.a+1 ≤ p.s.B) (m : Mem) (i j : Nat) : (p.binary m i j).time ≤ 524*p.s.B := by
  have he := Search.boundary_time (test := p.misses m i j) (T := 512)
    (fun _ => Nat.le_refl _) (p.a+1) 0
  unfold binary; omega

end Grid

open Fringe

theorem recover_left {A : List Nat} {a : Positions.Access} (ha : Positions.Correct A a)
    {l u r : Nat} (hl : l ≤ u) (hu : u ≤ r) (hr : r ≤ A.length) {f : Nat}
    (hf : peak A l r = f) (hs : peak A u r < f) :
    let out := front a A.length l u r ⟨0,f-1⟩
    Opt A l r out.val ∧ out.time ≤ 68+84*(u-l) := by
  let x := topKey A l r
  have ht : freq A l r x = f := hf
  have hx : 0 < freq A l u x := by
    have := freq_add A x hl hu
    have := upper A u r x
    omega
  let z : Best := ⟨0,f-1⟩
  let b := front a A.length l u r z
  have hh := front_run ha hl hu hr z
  obtain ⟨j,hj,hju,hk,he⟩ := first_hit hl hu hr hx
  have hc : freq A j r (Positions.key A j) ≤ b.val.freq := hh.dominates j hj (by omega)
  rw [hk,he] at hc
  have hv : Fits (freq A l r) b.val := by
    have hb : b.val = z ∨ Fits (freq A l r) b.val := hh.fits
    rcases hb with hb | h
    · rw [hb] at hc
      change _ ≤ f-1 at hc
      omega
    · exact h
  have hh' := Nat.le_trans hv (upper A l r b.val.key)
  have he' : b.val.freq = peak A l r := by omega
  have ht' : b.time + 64*(f-1) ≤ 4+84*(u-l)+64*b.val.freq := hh.time
  exact ⟨⟨hv,he'⟩,show b.time ≤ _ by omega⟩

end RangeMode.Cross
