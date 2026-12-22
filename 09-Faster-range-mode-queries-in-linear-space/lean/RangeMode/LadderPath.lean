module

public import RangeMode.DeepLow
public import RangeMode.SubsetResult
public import RangeMode.TinyDirections

@[expose] public section

namespace RangeMode.Ladder
open Probe Packed Thin Digits Deep Fringe

structure Path where
  B : Nat
  q : Nat
  t : Nat
  h : Nat
  ht : 0 < t
  tabs : t ∣ q

namespace Path

def F (z : Path) := 2^z.h
theorem f_pow (z : Path) : z.F = 2^z.h := rfl
theorem fp (z : Path) : 0 < z.F := Nat.pow_pos (by decide)
def raw (z : Path) (A : List Nat) (i j : Nat) := min (2^z.h) (peak A (i*z.B) (j*z.B))

def first (z : Path) (A : List Nat) (i f : Nat) :=
  threshold z.q (z.raw A i) f

theorem first_spec {z : Path} {A : List Nat} {i j : Nat} (hj : j < z.q) (f : Nat) :
    z.first A i f ≤ j ↔ f ≤ z.raw A i j := by
  apply threshold_spec _ hj
  intro x y h
  have hm := peak_mono A (i*z.B) (Nat.mul_le_mul_right (z.B) h)
  unfold raw; omega

def path (z : Path) (A : List Nat) (x : Nat) : Contour.Values := fun i => z.first A i (x+1)

theorem path_ok (z : Path) (A : List Nat) (x : Nat) : Contour.Row z.q (path z A x) := by
  constructor
  · intro i j hij
    apply count_le
    intro b _ hb
    have hu := Contour.peak_left A (Nat.mul_le_mul_right (z.B) hij) (b*z.B)
    replace hb := of_decide_eq_true hb
    apply decide_eq_true
    simp only [raw] at *
    omega
  · exact fun _ => threshold_le _ _ _
def lc (z : Path) := Contour.selWords z.t + z.F*Contour.rowWords (z.q/z.t)
def table (z : Path) (A : List Nat) := append (Contour.selWords z.t) (Contour.selTable z.t)
  (pack (Contour.rowWords (z.q/z.t)) (fun k => Contour.rowMem (z.q/z.t) z.t (path z A k)))
def read (z : Path) (m : Mem) (i f : Nat) :=
  let a := view m (Contour.selWords z.t)
  Contour.atRow (z.q/z.t) z.t m (view a ((f-1)*Contour.rowWords (z.q/z.t))) i

theorem low_ok {z : Path} {A : List Nat} {m : Mem}
    (hm : Agrees z.lc m (z.table A)) {i f : Nat} (hi : i < z.q) (hp : 0 < f) (hf : f ≤ z.F) :
    z.read m i f = z.first A i f := by
  have he := Contour.atRow_ok (path_ok z A (f-1)) z.ht (Nat.div_mul_cancel z.tabs).symm (left_part hm)
    (pack_at (right_part hm) (show f-1 < z.F by omega)) hi
  simp only [path,Nat.sub_add_cancel hp] at he
  exact he

def step (z : Path) (m : Mem) (i j f : Nat) : Work Bool :=
  ⟨if f = 0 then false else if z.F < f then true else decide (j < z.read m i f),128⟩

def capped (z : Path) (m : Mem) (i j : Nat) := Search.boundary (z.step m i j) (z.h+1) 0

theorem step_ok {z : Path} {A : List Nat} {m : Mem}
    (hm : Agrees z.lc m (z.table A)) {i j : Nat}
    (hi : i < z.q) (hj : j < z.q) (f : Nat) :
    (z.step m i j f).val = decide (z.raw A i j < f) := by
  by_cases h0 : f = 0
  · simp [step,h0]
  by_cases h1 : z.F < f
  · have hd := z.f_pow
    have he : z.raw A i j < f := Nat.lt_of_le_of_lt
      (Nat.min_le_left _ _) (by omega)
    simp [step,h0,h1,he]
  simp only [step,ite_eq_right h0,ite_eq_right h1,low_ok hm hi (by omega : 0 < f)
    (by omega : f ≤ z.F)]
  have ht := first_spec (A := A) (i := i) hj f
  have hv : j < z.first A i f ↔ z.raw A i j < f := by omega
  simp [hv]

theorem capped_ok {z : Path} {A : List Nat} {m : Mem}
    (hm : Agrees z.lc m (z.table A)) {i j : Nat}
    (hi : i < z.q) (hj : j < z.q) :
    (z.capped m i j).val = z.raw A i j := by
  have h := step_ok hm hi hj
  have hb : z.raw A i j ≤ z.F := by
    rw [z.f_pow]; exact Nat.min_le_left _ _
  have he : z.raw A i j < 0+2^(z.h+1) := by
    rw [Nat.pow_succ,← z.f_pow]; have := z.fp; omega
  have hx := Search.boundary_spec (test := z.step m i j) (lo := 0) (h := z.h+1)
    (by rw [h]; simp) (by rw [h,decide_eq_true he])
  obtain ⟨_,_,hl,hr⟩ := hx
  rw [h,decide_eq_false_iff_not] at hl
  rw [h,decide_eq_true_eq] at hr
  unfold capped; omega

theorem capped_time (z : Path) (m : Mem) (i j : Nat) :
    (z.capped m i j).time ≤ 138*(z.h+1)+2 := by
  rw [Nat.mul_comm 138]
  exact Search.boundary_time (test := z.step m i j) (T := 128) (fun _ => Nat.le_refl _) _ _

theorem first_read_spec {z : Path} {A : List Nat} {m : Mem}
    (hm : Agrees z.lc m (z.table A)) {i j f : Nat}
    (hi : i < z.q) (hj : j < z.q) (hp : 0 < f)
    (hf : f ≤ z.raw A i j) :
    let k := z.read m i f
    k ≤ j ∧ f ≤ z.raw A i k ∧
      ∀ v < k, z.raw A i v < f := by
  have hd : f ≤ z.F := by rw [z.f_pow]; exact Nat.le_trans hf (Nat.min_le_left _ _)
  rw [low_ok hm hi hp hd]
  have hk := (first_spec hj f).mpr hf
  refine ⟨hk,(first_spec (Nat.lt_of_le_of_lt hk hj) f).mp (Nat.le_refl _),?_⟩
  intro v hv
  exact Nat.lt_of_not_ge fun ht =>
    Nat.not_le_of_gt hv ((first_spec (Nat.lt_of_lt_of_le hv (Nat.le_trans hk (Nat.le_of_lt hj))) f).mpr ht)

end Path

end RangeMode.Ladder
