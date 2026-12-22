module

public import RangeMode.Expand
public import RangeMode.Select

@[expose] public section

/-! Span queries by capped frequency and a list of all globally frequent
keys. The same block decomposition works for both. -/
namespace RangeMode.Interior
open Fringe Thin

def raw (A : List Nat) (g b i j : Nat) := min (2^g) (peak A (i*2^b) (j*2^b))

theorem raw_row (A : List Nat) (g b i : Nat) : Unary.Row (2^g) (raw A g b i) := by
  constructor
  · intro j k hjk _
    have h := peak_mono A (i*2^b) (Nat.mul_le_mul_right (2^b) hjk)
    unfold raw; omega
  · exact fun _ _ => Nat.min_le_left _ _

def large (K : Keys) (P : Prefixes) (b i j : Nat) : Work Best :=
  let id := Directory.champion (score P i j) (2^b)
  ⟨⟨K id,score P i j id⟩, 32+64*2^b⟩

structure TopHeavy (A : List Nat) (s l r : Nat) (h : Best) : Prop where
  eq : h.freq = freq A l r h.key
  wins : ∀ x, s < freq A l r x → freq A l r x ≤ h.freq

theorem large_spec {A : List Nat} {K : Keys} {P : Prefixes} {b g i j : Nat}
    (hc : Covers A K g b)
    (hP : ∀ k < 2^b, score P i j k = freq A (i*2^b) (j*2^b) (K k)) :
    TopHeavy A (2^g) (i*2^b) (j*2^b) (large K P b i j).val := by
  let id := Directory.champion (score P i j) (2^b)
  have h := Directory.champion_spec (d := 2^b) (Nat.pow_pos (by decide)) (score P i j)
  refine ⟨hP id h.1,?_⟩
  intro x hx
  obtain ⟨k,hk,rfl⟩ := hc x (Nat.lt_of_lt_of_le hx (slice_count_bound _ _ _))
  rw [← hP k hk]
  exact h.2 k hk

theorem cap_max {A : List Nat} {s l r : Nat} {h : Best} (hh : TopHeavy A s l r h) :
    max (min s (peak A l r)) h.freq = peak A l r := by
  have hu : h.freq ≤ peak A l r := by rw [hh.eq]; exact upper _ _ _ _
  by_cases hv : s < peak A l r
  · have hw : peak A l r ≤ h.freq := hh.wins _ hv
    omega
  · omega

def restore (a : Positions.Access) (n b i k f : Nat) : Work Best :=
  back a n (i*2^b) ((k-1)*2^b) (k*2^b) ⟨0,f-1⟩

theorem restore_spec {A : List Nat} {a : Positions.Access} {g b i j k f : Nat}
    (ha : Positions.Correct A a) (hr : j*2^b ≤ A.length)
    (hp : 0 < f) (hf : peak A (i*2^b) (j*2^b) = f)
    (hk : k ≤ j) (hs : f ≤ raw A g b i k)
    (ht : ∀ z, z < k → raw A g b i z < f) :
    let out := restore a A.length b i k f
    Opt A (i*2^b) (j*2^b) out.val ∧ out.time ≤ 68 + 84*2^b := by
  have hik : i < k := by
    apply Nat.lt_of_not_ge
    intro hki
    rw [raw,empty_peak A (Nat.mul_le_mul_right _ hki)] at hs
    omega
  have h1 := Nat.mul_le_mul_right (2^b) (show i ≤ k-1 by omega)
  have h2 := Nat.mul_le_mul_right (2^b) (show k-1 ≤ k by omega)
  have h3 := Nat.mul_le_mul_right (2^b) hk
  have hu := peak_mono A (i*2^b) h3
  have hv := ht (k-1) (by omega)
  unfold raw at hs hv
  have he : peak A (i*2^b) (k*2^b) = f := by omega
  let out := restore a A.length b i k f
  obtain ⟨ho,hc⟩ := recover ha h1 h2 (Nat.le_trans h3 hr) he (by omega)
  change Opt A _ _ out.val at ho
  change out.time ≤ _ at hc
  have hx := ho.fits
  have hy := ho.eq
  have ht' := freq_add A out.val.key (Nat.le_trans h1 h2) h3
  have hw : k*2^b = (k-1)*2^b + 2^b := by
    rw [← Nat.succ_mul,show (k-1).succ=k by omega]
  change Opt A _ _ out.val ∧ out.time ≤ _
  unfold Fits at hx
  exact ⟨⟨by unfold Fits; omega,by omega⟩,by omega⟩

def span (a : Positions.Access) (K : Keys) (P : Prefixes) (row : Mem)
    (n g b w i j : Nat) : Work Best :=
  let high := large K P b i j
  let cap := Unary.lookup g w row j
  Work.charge (30+high.time+cap.time)
    (if cap.val ≤ high.val.freq then ⟨high.val,4⟩
     else
       let k := Unary.first g w row cap.val
       Work.charge (20+k.time) (restore a n b i k.val cap.val))

def spanTime (g b w : Nat) := 150 + 148*2^b + 2*Unary.selectTime g w

theorem span_spec {A : List Nat} {a : Positions.Access} {K : Keys} {P : Prefixes}
    {row : Mem} {g b w i j : Nat} (ha : Positions.Correct A a) (hc : Covers A K g b)
    (hP : ∀ k < 2^b, score P i j k = freq A (i*2^b) (j*2^b) (K k))
    (hm : Agrees (Unary.slots (2^g) w) row (Unary.write (2^g) w (raw A g b i)))
    (hw : 0 < w) (hj : j ≤ 2^g) (hr : j*2^b ≤ A.length) :
    let out := span a K P row A.length g b w i j
    Opt A (i*2^b) (j*2^b) out.val ∧ out.time ≤ spanTime g b w := by
  let high := large K P b i j
  have hh : TopHeavy A (2^g) (i*2^b) (j*2^b) high.val := large_spec hc hP
  have hs : high.time = 32+64*2^b := rfl
  have hf := raw_row A g b i
  have he := Unary.lookup_eq hw hm hf hj
  have ht := Unary.lookup_time hw g row j
  have hmax : max (raw A g b i j) high.val.freq = peak A (i*2^b) (j*2^b) := cap_max hh
  unfold span
  simp only [he]
  rw [show large K P b i j = high from rfl]
  split
  · refine ⟨⟨Nat.le_of_eq hh.eq,?_⟩,?_⟩
    · dsimp [Work.charge]; omega
    · dsimp [Work.charge,spanTime]; omega
  · rename_i hsmall
    have hu : 0 < raw A g b i j := by omega
    obtain ⟨hk,hv,hz⟩ := Unary.first_spec hw hm hf hj hu (Nat.le_refl _)
    have hopt : peak A (i*2^b) (j*2^b) = raw A g b i j := by omega
    obtain ⟨ho,hrc⟩ := restore_spec ha hr hu hopt hk hv hz
    have htc := Unary.first_time hw g row (raw A g b i j)
    exact ⟨ho,by dsimp [Work.charge,spanTime]; omega⟩

end RangeMode.Interior
