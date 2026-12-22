module

public import RangeMode.DeepConfig

@[expose] public section

namespace RangeMode.Deep.Config
open Probe Packed Thin Fringe

def first (z : Config) (A : List Nat) (i f : Nat) :=
  threshold z.Q (Interior.raw A z.a z.b i) f

theorem first_spec {z : Config} {A : List Nat} {i j : Nat} (hj : j < z.Q) (f : Nat) :
    z.first A i f ≤ j ↔ f ≤ Interior.raw A z.a z.b i j := by
  apply threshold_spec _ hj
  intro x y h
  have hm := peak_mono A (i*2^z.b) (Nat.mul_le_mul_right (2^z.b) h)
  unfold Interior.raw; omega

def path (z : Config) (A : List Nat) (x : Nat) : Contour.Values := fun i => z.first A i (x+1)

theorem path_ok (z : Config) (A : List Nat) (x : Nat) : Contour.Row z.Q (path z A x) := by
  constructor
  · intro i j hij
    apply count_le
    intro b _ hb
    have hu := Contour.peak_left A (Nat.mul_le_mul_right (2^z.b) hij) (b*2^z.b)
    replace hb := of_decide_eq_true hb
    apply decide_eq_true
    simp only [Interior.raw] at *
    omega
  · exact fun _ => threshold_le _ _ _
def lc (z : Config) := z.frame.shelfSize z.F
def table (z : Config) (A : List Nat) := z.frame.shelf (path z A)
def read (z : Config) (m : Mem) (i f : Nat) := z.frame.extract m (f-1) i

theorem low_ok {z : Config} {A : List Nat} {m : Mem}
    (hm : Agrees z.lc m (z.table A)) {i f : Nat} (hi : i < z.Q) (hp : 0 < f) (hf : f ≤ z.F) :
    z.read m i f = z.first A i f := by
  have he := Frame.extract_eq z.tabs hm (show f-1 < z.F by omega) hi (path_ok z A _)
  simp only [path,Nat.sub_add_cancel hp] at he
  exact he

def step (z : Config) (m : Mem) (i j f : Nat) : Work Bool :=
  ⟨if f = 0 then false else if z.F < f then true else decide (j < z.read m i f),128⟩

def capped (z : Config) (m : Mem) (i j : Nat) := Search.boundary (z.step m i j) (z.a+1) 0

theorem step_ok {z : Config} {A : List Nat} {m : Mem}
    (hm : Agrees z.lc m (z.table A)) {i j : Nat}
    (hi : i < z.Q) (hj : j < z.Q) (f : Nat) :
    (z.step m i j f).val = decide (Interior.raw A z.a z.b i j < f) := by
  by_cases h0 : f = 0
  · simp [step,h0]
  by_cases h1 : z.F < f
  · have hd := z.f_pow
    have he : Interior.raw A z.a z.b i j < f := Nat.lt_of_le_of_lt
      (Nat.min_le_left _ _) (by omega)
    simp [step,h0,h1,he]
  simp only [step,ite_eq_right h0,ite_eq_right h1,low_ok hm hi (by omega : 0 < f)
    (by omega : f ≤ z.F)]
  have ht := first_spec (A := A) (i := i) hj f
  have hv : j < z.first A i f ↔ Interior.raw A z.a z.b i j < f := by omega
  simp [hv]

theorem capped_ok {z : Config} {A : List Nat} {m : Mem}
    (hm : Agrees z.lc m (z.table A)) {i j : Nat}
    (hi : i < z.Q) (hj : j < z.Q) :
    (z.capped m i j).val = Interior.raw A z.a z.b i j := by
  have h := step_ok hm hi hj
  have hb : Interior.raw A z.a z.b i j ≤ z.F := by
    rw [z.f_pow]; exact Nat.min_le_left _ _
  have he : Interior.raw A z.a z.b i j < 0+2^(z.a+1) := by
    rw [Nat.pow_succ,← z.f_pow]; have := z.fp; omega
  have hx := Search.boundary_spec (test := z.step m i j) (lo := 0) (h := z.a+1)
    (by rw [h]; simp) (by rw [h,decide_eq_true he])
  obtain ⟨_,_,hl,hr⟩ := hx
  rw [h,decide_eq_false_iff_not] at hl
  rw [h,decide_eq_true_eq] at hr
  unfold capped; omega

theorem capped_time (z : Config) (m : Mem) (i j : Nat) :
    (z.capped m i j).time ≤ 138*(z.a+1)+2 := by
  rw [Nat.mul_comm 138]
  exact Search.boundary_time (test := z.step m i j) (T := 128) (fun _ => Nat.le_refl _) _ _

theorem first_read_spec {z : Config} {A : List Nat} {m : Mem}
    (hm : Agrees z.lc m (z.table A)) {i j f : Nat}
    (hi : i < z.Q) (hj : j < z.Q) (hp : 0 < f)
    (hf : f ≤ Interior.raw A z.a z.b i j) :
    let k := z.read m i f
    k ≤ j ∧ f ≤ Interior.raw A z.a z.b i k ∧
      ∀ v < k, Interior.raw A z.a z.b i v < f := by
  have hd : f ≤ z.F := by rw [z.f_pow]; exact Nat.le_trans hf (Nat.min_le_left _ _)
  rw [low_ok hm hi hp hd]
  have hk := (first_spec hj f).mpr hf
  refine ⟨hk,(first_spec (Nat.lt_of_le_of_lt hk hj) f).mp (Nat.le_refl _),?_⟩
  intro v hv
  exact Nat.lt_of_not_ge fun ht =>
    Nat.not_le_of_gt hv ((first_spec (Nat.lt_of_lt_of_le hv (Nat.le_trans hk (Nat.le_of_lt hj))) f).mpr ht)

end RangeMode.Deep.Config
