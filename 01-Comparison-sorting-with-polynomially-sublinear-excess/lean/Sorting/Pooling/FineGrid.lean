module

public import Sorting.Pooling.Samples

@[expose] public section

/-!
# Fitting the displacement lattice inside a long slot and counting collisions
-/

namespace Sorting.Pooling.Fold
open Finset

noncomputable section


open scoped Classical
open Jitter (node)
variable {h c : ℝ} {R K : ℕ} {n : Noise h} {s : Span} {e x : ℝ} {i : ℕ}

def near (s : Span) (K : ℕ) (c : ℝ) (i : ℕ) (e : ℝ) : Prop :=
  |node s K i-(c+e)| ≤ s.len/(2*K)

structure Located (s : Span) (R : ℕ) (c : ℝ) : Prop where
  low : 4809/10000 ≤ (R:ℝ)*s.len
  high : (R:ℝ)*s.len ≤ 4871/10000
  close : |s.mid-c| * R ≤ 1/10000

theorem Located.interior (l : Located s R c) (v : FullNoise R K n)
    (he : e ∈ n.points) : s.lo < c+e ∧ c+e < s.hi := by
  have hb := v.radius _ he
  have he₁ : |e| ≤ (24/100)/R := (le_div_iff₀ v.rp).mpr hb
  have he₂ : |s.mid-c| ≤ (1/10000)/R := (le_div_iff₀ v.rp).mpr l.close
  have hl : (4809/10000)/R ≤ s.len := (div_le_iff₀ v.rp).mpr (by rw [mul_comm];exact l.low)
  obtain ⟨h₁,h₂⟩ := abs_le.mp he₁
  obtain ⟨h₃,h₄⟩ := abs_le.mp he₂
  rw [div_right_comm] at h₁ h₂ h₃ h₄ hl
  unfold Span.mid at h₃ h₄
  unfold Span.len at hl
  constructor <;> linarith only [h₁,h₂,h₃,h₄,hl,one_div_pos.mpr v.rp,
    show (24:ℝ)/R=24*(1/R) by ring,show (4809:ℝ)/R=4809*(1/R) by ring]

def index (s : Span) (K : ℕ) (x : ℝ) := ⌊(x-s.lo)/(s.len/K)⌋₊

theorem selected (hk : 0 < (K:ℝ)) (hl : s.lo < x) (hh : x < s.hi) :
    index s K x ∈ range K ∧ |node s K (index s K x)-x| ≤ s.len/(2*K) := by
  have hp := div_pos s.pos hk
  have ht := (div_nonneg (sub_nonneg.mpr hl.le) hp.le)
  have h₁ : (index s K x:ℝ)*(s.len/K) ≤ x-s.lo := (le_div_iff₀ hp).mp (Nat.floor_le ht)
  have h₂ : x-s.lo < ((index s K x:ℝ)+1)*(s.len/K) :=
    (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one _)
  constructor
  · rw [mem_range,index,Nat.floor_lt ht,div_lt_iff₀ hp,mul_div_cancel₀ _ hk.ne']
    unfold Span.len
    linarith only [hh]
  · rw [node,show ((index s K x:ℝ)+1/2)/K*s.len =
        ((index s K x:ℝ)+1/2)*(s.len/K) by ring,
      show s.len/(2*K) = (s.len/K)/2 by ring,abs_le]
    constructor <;> linarith only [h₁,h₂]

theorem Located.multiplicity (l : Located s R c) (v : FullNoise R K n)
    (i : ℕ) {u : Finset ℝ} (hu : u ⊆ n.points)
    (hn : ∀ e ∈ u, near s K c i e) :
    2*prob*(K:ℝ)*u.card ≤ n.points.card := by
  let d := s.len/(2*K)
  have hk := v.kp
  have hd : 0 < d := div_pos s.pos (by positivity)
  have h₁ (e : ℝ) (he : e ∈ u) :
      node s K i-c-d ≤ id e ∧ id e ≤ node s K i-c+d := by
    have hh : |node s K i-(c+e)| ≤ d := hn e he
    rw [abs_le] at hh
    dsimp only [id]
    constructor <;> linarith only [hh.1,hh.2]
  have hs := (v.spaced.sub hu).pack v.wp (by linarith only [hd]) h₁
  have ht := mul_le_mul_of_nonneg_right hs v.wp.le
  rw [add_mul,div_mul_cancel₀ _ v.wp.ne'] at ht
  have ha : 2*d*K = s.len := by unfold d;field_simp
  have hb := mul_le_mul_of_nonneg_right ht (mul_pos v.rp v.kp).le
  apply (mul_le_mul_iff_of_pos_right (mul_pos v.rp v.wp)).mp
  unfold prob
  linarith only [hb,congrArg (fun a => (R:ℝ)*a) ha,v.step,v.many,l.high]


theorem Located.dominates (l : Located s R c) (v : FullNoise R K n)
    {F : ℝ → ℝ} {G : ℕ → ℝ} (hg : ∀ i, 0 ≤ G i)
    (hh : ∀ e ∈ n.points, ∀ i, near s K c i e → F e ≤ G i) :
    2*prob*average n F ≤ mean K G := by
  let f (e : ℝ) := index s K (c+e)
  have hn (e) (he : e ∈ n.points) : f e ∈ range K ∧ near s K c (f e) e :=
    selected v.kp (l.interior v he).1 (l.interior v he).2
  have hh' (i : ℕ) (_ : i ∈ range K) :
      2*prob*K*(∑ e ∈ n.points.filter (fun e => f e = i), F e) ≤ n.points.card*G i := by
    let u := n.points.filter (fun e => f e = i)
    have h₁ (e) (he : e ∈ u) : near s K c i e := by
      rw [←(mem_filter.mp he).2]
      exact (hn _ (mem_filter.mp he).1).2
    have ht := l.multiplicity v i (show u ⊆ n.points from filter_subset _ _) h₁
    have hb := sum_le_size (fun e he => hh e (mem_filter.mp he).1 i (h₁ e he))
    apply le_trans (mul_le_mul_of_nonneg_left hb
      (show 0 ≤ 2*prob*K by have := prob_pos;positivity))
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ht (hg _)
  have he := sum_le_sum hh'
  rw [←mul_sum,←mul_sum,sum_fiberwise_of_maps_to (fun e he => (hn e he).1)] at he
  rw [average,mean,←mul_div_assoc,div_le_div_iff₀ n.count v.kp]
  linarith only [he]


end
end Sorting.Pooling.Fold
