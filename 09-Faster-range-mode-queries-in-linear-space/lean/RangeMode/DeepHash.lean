module

public import RangeMode.PackedPlan
public import RangeMode.RunChoose

@[expose] public section

/-! A family of short labels. Use a register twice as wide as the
input. Counting short arcs can then be done without a coprimality
hypothesis on either the multiplier or the differences. -/
namespace RangeMode.Deep
open Probe Packed

abbrev Vec := Nat → Nat
abbrev Mask := Nat → Bool

theorem inject_count {n m : Nat} {f : Mask} (g : Vec)
    (hb : ∀ i < n, f i → g i < m)
    (hu : ∀ i < n, ∀ j < n, f i → f j → g i = g j → i = j) :
    total n (fun i => bit (f i)) ≤ m := by
  let a := fun i j => bit (f i && decide (g i = j))
  apply Nat.le_trans (m := total n (fun i => total m (a i)))
  · apply total_le; intro i hi
    cases e : f i with
    | false => exact Nat.zero_le _
    | true =>
      apply Nat.le_trans _ (one_term (hb i hi e) _)
      simp [a,e]
  rw [total_flip]
  simpa only [Nat.mul_one] using total_bound (n := m) (a := 1) (f := fun j =>
    total n (fun i => a i j)) (by
      intro j _
      apply total_single
      intro i hi k hk h h'
      simp only [Bool.and_eq_true,decide_eq_true_eq] at h h'
      exact hu i hi k hk h.1 h'.1 (h.2.trans h'.2.symm))

def short (N C z x : Nat) := z*x%N/C
def crossed (N z x y : Nat) := z*y/N-z*x/N

theorem arc {N C z x y d : Nat} (hn : 0 < N) (hc : 0 < C) (hz : z < N)
    (hd : 0 < d) (h : y = x+d) (he : short N C z x = short N C z y) :
    crossed N z x y ≤ d ∧ z*d < N*crossed N z x y+C ∧ N*crossed N z x y < z*d+C := by
  have hl := Nat.div_le_div_right (Nat.mul_le_mul_left z (show x ≤ y by omega)) (c := N)
  have hr := Nat.mod_add_div (z*x) N
  have hs := Nat.mod_add_div (z*y) N
  have hp := Nat.mod_lt (z*x) hn
  have ht := Nat.mod_lt (z*y) hn
  have hu := Nat.mod_add_div (z*x%N) C
  have hv := Nat.mod_add_div (z*y%N) C
  unfold short at he
  rw [he] at hu
  have hw := Nat.mod_lt (z*x%N) hc
  have hw' := Nat.mod_lt (z*y%N) hc
  have hz' := Nat.mul_lt_mul_of_pos_right hz hd
  have hy : z*y = z*x+z*d := by rw [h,Nat.mul_add]
  have hg : N*crossed N z x y = N*(z*y/N)-N*(z*x/N) := Nat.mul_sub _ _ _
  have hh := Nat.mul_le_mul_left N hl
  refine ⟨?_,by omega,by omega⟩
  apply Nat.le_of_lt_succ
  apply Nat.lt_of_mul_lt_mul_left (a := N)
  rw [Nat.mul_succ]
  omega

theorem apart {C K q d i j : Nat} (hk : 2*C < K*d)
    (hi : q < i*d+C) (hj : j*d < q+C) (he : i%K = j%K) : ¬ i < j := by
  intro h
  have ha := Nat.mod_add_div i K
  have hb := Nat.mod_add_div j K
  rw [he] at ha
  have hh : i/K < j/K := Nat.lt_of_mul_lt_mul_left (a := K) (by omega)
  have hl := Nat.mul_le_mul_left K (show i/K+1 ≤ j/K from hh)
  rw [Nat.mul_succ] at hl
  have hu := Nat.mul_le_mul_right d (show i+K ≤ j by omega)
  rw [Nat.add_mul] at hu
  omega

theorem few {N C x y : Nat} (hn : 0 < N) (h : x < y) (hy : y ≤ C) :
    total N (fun z => bit (decide (short N C z x = short N C z y))) ≤ 6*C := by
  let d := y-x
  let K := 2*C/d+1
  have hd : 0 < d := by unfold d; omega
  have hd' : d ≤ C := by unfold d; omega
  have hK : 0 < K := Nat.zero_lt_succ _
  have hl : 2*C < K*d := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
  have hu : K*d ≤ 3*C := by
    rw [show K*d = 2*C/d*d+d from Nat.succ_mul _ _]
    have := Nat.div_mul_le_self (2*C) d
    omega
  have hv : (d+1)*K ≤ 6*C := by
    have := Nat.le_mul_of_pos_right K hd
    rw [Nat.succ_mul,Nat.mul_comm d]; omega
  have ha := fun z hz hh => arc (x := x) (y := y) hn (by omega : 0 < C)
    (show z < N from hz) hd (by unfold d; omega) (of_decide_eq_true hh)
  apply Nat.le_trans _ hv
  apply inject_count (fun z => crossed N z x y*K+z%K)
  · intro z hz hh
    have hb := Nat.mul_le_mul_right K (ha z hz hh).1
    have := Nat.mod_lt z hK
    rw [Nat.succ_mul]; omega
  · intro i hi j hj h1 h2 he
    have ht : i%K = j%K := by
      simpa only [Nat.mul_add_mod',Nat.add_mod,Nat.mul_mod_left,Nat.zero_add,
        Nat.mod_mod] using congrArg (·%K) he
    have hq : crossed N i x y = crossed N j x y :=
      Nat.eq_of_mul_eq_mul_right hK (by omega)
    obtain ⟨_,ai,bi⟩ := ha i hi h1
    obtain ⟨_,aj,bj⟩ := ha j hj h2
    rw [hq] at ai bi
    have := apart hl bi aj ht
    have := apart hl bj ai ht.symm
    omega

def hash (b w z x : Nat) := short (2^(2*b)) (2^(2*b-w)) z x

theorem hash_bound {b w : Nat} (h : w ≤ b) (z x : Nat) : hash b w z x < 2^w := by
  rw [hash,short,Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide)),← Nat.pow_add,
    Nat.add_sub_of_le (by omega : w ≤ 2*b)]
  exact Nat.mod_lt _ (Nat.pow_pos (by decide))

theorem collision {b w x y : Nat} (h : w ≤ b) (hx : x < 2^b) (hy : y < 2^b)
    (hne : x ≠ y) :
    total (2^(2*b)) (fun z => bit (decide (hash b w z x = hash b w z y))) ≤
      6*2^(2*b-w) := by
  have hp : 2^b ≤ 2^(2*b-w) := Nat.pow_le_pow_right (by decide) (by omega)
  unfold hash
  by_cases he : x < y
  · exact few (Nat.pow_pos (by decide)) he (by omega)
  · apply Nat.le_trans _ (few (N := 2^(2*b)) (C := 2^(2*b-w)) (Nat.pow_pos (by decide))
      (by omega : y < x) (by omega))
    apply count_le
    intro z _ hh
    exact decide_eq_true (of_decide_eq_true hh).symm

end RangeMode.Deep
