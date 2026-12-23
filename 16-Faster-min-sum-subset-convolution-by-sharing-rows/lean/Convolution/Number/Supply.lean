module

public import Convolution.Number.Primes
public import Convolution.Bounds

@[expose] public section
set_option autoImplicit false

/-! A prime-count bound with explicit endpoints. -/

namespace MSSC

def diffs (L : Nat) : Nat → Nat → Nat
  | 0, a => L / a
  | k+1, a => diffs L k a - diffs L k (a+1)

variable {L N a k w : Nat}

theorem diff_step (h : (a+k+1) * diffs L k (a+1) = a * diffs L k a) :
    (a+k+1)*diffs L (k+1) a = (k+1)*diffs L k a := by
  rw [diffs,Nat.mul_sub,h,show a+k+1 = a+(k+1) by omega, Nat.add_mul]
  omega

theorem diff_ratio (hd : ∀ i, 0 < i → i < N → i ∣ L) (ha : 0 < a) (hk : a+k+1 < N) :
    (a+k+1)*diffs L k (a+1) = a*diffs L k a := by
  induction k generalizing a with
  | zero =>
    rw [Nat.add_zero,diffs,diffs,Nat.mul_div_cancel' (hd _ (by omega) hk),
      Nat.mul_div_cancel' (hd _ ha (by omega))]
  | succ k ih =>
    have h := ih ha (by omega)
    have h' := ih (a := a+1) (by omega) (by omega)
    rw [show a+(k+1)+1 = a+1+k+1 by omega,diff_step h']
    apply Nat.eq_of_mul_eq_mul_left (show 0 < a+k+1 by omega)
    rw [Nat.mul_left_comm,h,Nat.mul_left_comm (a+k+1) a,diff_step h,Nat.mul_left_comm]

theorem diff_pos (hL : 0 < L) (hd : ∀ i, 0 < i → i < N → i ∣ L) (ha : 0 < a)
    (hk : a+k < N) : 0 < diffs L k a := by
  induction k with
  | zero =>
    rw [diffs]
    exact Nat.div_pos (Nat.le_of_dvd hL (hd _ ha (by omega))) ha
  | succ k ih =>
    apply Nat.pos_of_mul_pos_left (a := a+k+1)
    rw [diff_step (diff_ratio hd ha (by omega))]
    exact Nat.mul_pos (by omega) (ih (by omega))

theorem diff_decay (hd : ∀ i, 0 < i → i < N → i ∣ L) (ha : 0 < a) (hk : a+k < N)
    (hs : k ≤ a) : 2^k * diffs L k a ≤ L := by
  induction k with
  | zero => rw [Nat.pow_zero,Nat.one_mul,diffs]; exact Nat.div_le_self _ _
  | succ k ih =>
    have h : 2 * diffs L (k+1) a ≤ diffs L k a := by
      apply Nat.le_of_mul_le_mul_left _ (Nat.zero_lt_succ k)
      rw [← Nat.mul_assoc,← diff_step (diff_ratio hd ha (by omega))]
      exact Nat.mul_le_mul_right _ (by omega)
    rw [Nat.pow_succ,Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left _ h) (ih (by omega) (by omega))

theorem multiple_large (hL : 0 < L) (hd : ∀ i, 0 < i → i < N → i ∣ L)
    (hk : 2*k < N) : 2^k ≤ L := by
  cases k with
  | zero => rw [Nat.pow_zero]; exact hL
  | succ k =>
    have ht : k+1+(k+1) < N := by omega
    exact Nat.le_trans (Nat.le_mul_of_pos_right _
      (diff_pos hL hd (Nat.zero_lt_succ k) ht))
      (diff_decay hd (by omega) ht (Nat.le_refl _))

theorem count_primes (k w : Nat) (hk : 2*k < 2^w) :
    k ≤ w*w*(primes (2^w)).length := by
  let l := primes (2^w)
  let L := l.prod^w
  have hp : 0 < L :=
    Nat.pow_pos (prod_pos fun _ h => (mem_primes.mp h).2)
  have hd : ∀ i, 0 < i → i < 2^w → i ∣ L :=
    fun _ ha hh => common_multiple _ _ _ ha hh hh
  have he : l.prod ≤ (2^w)^l.length :=
    prod_below (fun _ h => Nat.le_of_lt (mem_primes.mp h).1)
  apply (Nat.pow_le_pow_iff_right (a := 2) (by decide)).mp
  apply Nat.le_trans (multiple_large hp hd hk)
  apply Nat.le_trans (Nat.pow_le_pow_left he w)
  rw [← Nat.pow_mul,← Nat.pow_mul,Nat.mul_right_comm,← Nat.mul_assoc]
  exact Nat.le_refl _

/-- A seed of length h is tried on size N. The extra bits supply a
polynomial factor in N large enough for many primes above the threshold. -/
def extraBits (N : Nat) := 20 + 4 * bits (N+2)
def ceiling (N h : Nat) := 2^(h + extraBits N)
def pool (N h : Nat) := (primes (ceiling N h)).filter (fun p => decide (2^h ≤ p))

@[simp] theorem mem_pool {h p : Nat} :
    p ∈ pool N h ↔ (p < ceiling N h ∧ Prime p) ∧ 2^h ≤ p := by simp [pool]

theorem pool_nodup (N h : Nat) : (pool N h).Nodup := (primes_nodup _).filter _

theorem extra_bound (N : Nat) : extraBits N ≤ 20*(N+2) := by
  have := Nat.log2_le_self (N+2)
  unfold extraBits bits
  omega

theorem prime_room (N h : Nat) (hh : h ≤ N) :
    2*((h+extraBits N)*(h+extraBits N)*(5*(N+2)*2^h)) < ceiling N h := by
  let t := N+2
  have ht : 1 ≤ t := by unfold t; omega
  have e : h + extraBits N ≤ 21*t := by have := extra_bound N; unfold t; omega
  have u : t ≤ 2^bits t := bits_pow_bound _
  rw [ceiling,Nat.pow_add,Nat.mul_comm (2^h)]
  calc
    _ ≤ 2*((21*t)*(21*t)*(5*t*2^h)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul e e))
    _ = (4410*t^3)*2^h := by grind
    _ < (2^20*t^4)*2^h := by
      apply (Nat.mul_lt_mul_right (Nat.pow_pos (by decide : 0 < 2))).mpr
      rw [Nat.pow_succ t 3,Nat.mul_comm (t^3),← Nat.mul_assoc]
      exact (Nat.mul_lt_mul_right (Nat.pow_pos ht)).mpr
        (Nat.lt_of_lt_of_le (by decide : 4410 < 2^20) (Nat.le_mul_of_pos_right _ ht))
    _ ≤ 2^(extraBits N)*2^h := by
      rw [extraBits,Nat.pow_add,Nat.mul_comm 4,Nat.pow_mul]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left u _))

theorem filter_complement {A : Type} (p : A → Bool) (l : List A) :
    (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
  induction l with
  | nil => rfl
  | cons x l ih => cases h : p x <;> simp [h] <;> omega

theorem remaining {l : List Nat} {c N : Nat} (hl : l.Nodup) (p : 5*(N+2)*c ≤ l.length) :
    (N+2) * (4*c) ≤ (l.filter (fun x => decide (c ≤ x))).length := by
  have u : (l.filter (fun x => !decide (c ≤ x))).length ≤ c := by
    apply Nat.le_trans _ (Nat.le_of_eq (List.length_range (n := c)))
    apply List.Nodup.length_le_of_subset (hl.filter _)
    intro x hx
    exact List.mem_range.mpr (by have := (List.mem_filter.mp hx).2; simp at this; omega)
  have ht := filter_complement (fun x => decide (c ≤ x)) l
  rw [Nat.mul_assoc,Nat.add_mul] at p
  rw [Nat.mul_left_comm,Nat.add_mul]
  omega

theorem pool_size (N h : Nat) (hh : h ≤ N) :
    (N+2) * (4*2^h) ≤ (pool N h).length := by
  have he := count_primes _ _ (prime_room N h hh)
  have hw : 0 < h + extraBits N := by unfold extraBits; omega
  have p : 5*(N+2)*2^h ≤ (primes (ceiling N h)).length :=
    Nat.le_of_mul_le_mul_left he (Nat.mul_pos hw hw)
  exact remaining (primes_nodup _) p

end MSSC
