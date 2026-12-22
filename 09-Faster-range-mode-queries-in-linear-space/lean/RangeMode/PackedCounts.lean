module

public import RangeMode.PackedHitting

@[expose] public section

/-! Compressed increments and the induced ranking for choosing a pivot.
A large increment disqualifies a key as a pivot but includes that key
in the exact scan, independently of all rounded comparisons. -/
namespace RangeMode.Packed
open Probe Patch
namespace Plan

structure Counts (z : Plan) (P : Prefixes) : Prop where
  mono : ∀ k < z.D, ∀ i j, i ≤ j → P k i ≤ P k j
  bound : ∀ k < z.D, ∀ i, P k i ≤ z.N
  growth : ∀ i j, i ≤ j → total z.D (fun k => P k j-P k i) ≤ (j-i)*z.B
  mass : total z.D (fun k => P k z.Q) ≤ z.Q*z.B

def inc (z : Plan) (P : Prefixes) (i k : Nat) :=
  min (P k i-P k (z.start i)) (z.W+1)

def good (z : Plan) (P : Prefixes) (i j k : Nat) :=
  decide (z.inc P i k ≤ z.W ∧ z.inc P j k ≤ z.W)

/-- The bias is necessary only for defining a ranking on reversed
endpoint pairs. All legal answer computations use ordinary counts. -/
def rating (z : Plan) (P : Prefixes) (i j k : Nat) :=
  if z.good P i j k then z.N+1+P k j-P k i else 0

def rawScore (z : Plan) (P : Prefixes) (i j k : Nat) := z.N+1+P k j-P k i

/-- The top cutoff is on all coordinates, before excluding bad pivots.
It is monotone on the entire oriented grid and can be prepared in batches. -/
def want (z : Plan) (P : Prefixes) : Want :=
  fun i j k => z.good P i j k && near z.D (3*z.B) (z.rawScore P i j) k

def sample (z : Plan) (P : Prefixes) := z.pivot (z.want P)

theorem sample_lt (z : Plan) (P : Prefixes) (s : Nat) : z.sample P s < z.D :=
  z.pivot_lt _ _

theorem inc_bound (z : Plan) (P : Prefixes) (i k : Nat) :
    z.inc P i k ≤ z.W+1 := Nat.min_le_right _ _

theorem inc_eq {z : Plan} {P : Prefixes} (h : z.Counts P) {i k : Nat}
    (hk : k < z.D) (hi : z.inc P i k ≤ z.W) :
    P k (z.start i)+z.inc P i k = P k i := by
  have hu := h.mono k hk _ _ (z.segment i).1
  unfold inc at *
  omega

theorem rating_good {z : Plan} {P : Prefixes} (h : z.Counts P) {i j k : Nat}
    (hk : k < z.D) : 0 < z.rating P i j k ↔ z.good P i j k = true := by
  have hb := h.bound k hk i
  cases he : z.good P i j k with
  | false => simp [rating,he]
  | true => rw [rating,ite_eq_left he]; exact iff_of_true (by omega) rfl

theorem rating_eq {z : Plan} {P : Prefixes} (h : z.Counts P) {i j k : Nat}
    (hk : k < z.D) (hf : z.good P i j k = true) :
    z.rating P i j k + P k i = z.N+1+P k j := by
  have hb := h.bound k hk i
  rw [rating,ite_eq_left hf]; omega

theorem legal_rating {z : Plan} {P : Prefixes} (h : z.Counts P) {i j k : Nat}
    (hk : k < z.D) (hf : z.good P i j k = true) (hi : i ≤ j) :
    z.rating P i j k = z.N+1+score P i j k := by
  have hb := h.mono k hk i j hi
  rw [rating,ite_eq_left hf,score]; omega

theorem bad_side {z : Plan} {P : Prefixes} (h : z.Counts P) (i : Nat) :
    total z.D (fun k => bit (decide (z.W < z.inc P i k))) ≤ z.B := by
  have hd := z.segment i
  apply Nat.le_of_mul_le_mul_left _ z.wp
  rw [← total_scale]
  apply Nat.le_trans _ (Nat.le_trans (h.growth _ _ hd.1)
    (Nat.mul_le_mul_right _ (by omega : i-z.start i ≤ z.W)))
  apply total_le
  intro k _
  by_cases hb : z.W < z.inc P i k
  · simp only [hb,decide_true,show bit true = 1 from rfl,Nat.mul_one]
    unfold inc at hb
    omega
  · simp [hb,bit]

theorem bad_pair {z : Plan} {P : Prefixes} (h : z.Counts P) (i j : Nat) :
    total z.D (fun k => bit (!z.good P i j k)) ≤ 2*z.B := by
  rw [Nat.two_mul]
  apply Nat.le_trans _ (Nat.add_le_add (bad_side h i) (bad_side h j))
  rw [← total_add]
  apply total_le
  intro k _
  simp only [good,bit,Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq]
  split <;> split <;> split <;> omega

theorem many_good {z : Plan} {P : Prefixes} (h : z.Counts P) (i j : Nat) :
    z.B ≤ more z.D (z.rating P i j) 0 := by
  have he : z.D ≤ more z.D (z.rating P i j) 0 +
      total z.D (fun k => bit (!z.good P i j k)) := by
    rw [more,← total_add]
    apply Nat.le_trans (Nat.le_of_eq (show z.D = total z.D (fun _ => 1) by simp [total_const]))
    apply total_le
    intro k hk
    have ht := rating_good (i := i) (j := j) h hk
    cases e : z.good P i j k with
    | true => rw [decide_eq_true (ht.mpr e)]; decide
    | false => exact Nat.le_add_left _ _
  have := bad_pair h i j
  have := z.four
  omega

theorem all_positive {z : Plan} {P : Prefixes} (h : z.Counts P) (i j : Nat) :
    more z.D (z.rawScore P i j) 0 = z.D := by
  have he (k : Nat) (hk : k < z.D) : bit (decide (0 < z.rawScore P i j k)) = 1 := by
    have := h.bound k hk i
    exact bit_eq (decide_eq_true (by unfold rawScore; omega))
  rw [more,total_congr he,total_const,Nat.mul_one]

theorem enough {z : Plan} {P : Prefixes} (h : z.Counts P) : z.Plenty (z.want P) := by
  intro i _ j _
  have hv : 3*z.B ≤ more z.D (z.rawScore P i j) 0 := by rw [all_positive h]; have := z.four; omega
  have hh := many_near z.dp (Nat.mul_pos (by decide : 0 < 3) z.bp) hv
  have hu : 3*z.B ≤ total z.D (fun k => bit (z.want P i j k)) +
      total z.D (fun k => bit (!z.good P i j k)) := by
    rw [← total_add]
    apply Nat.le_trans hh
    apply total_le
    intro k _
    unfold want
    cases z.good P i j k <;> cases near z.D (3*z.B) (z.rawScore P i j) k <;> decide
  have := bad_pair h i j
  omega

theorem rating_le (z : Plan) (P : Prefixes) (i j k : Nat) :
    z.rating P i j k ≤ z.rawScore P i j k := by
  unfold rating rawScore
  split <;> omega

def best (z : Plan) (P : Prefixes) (i j : Nat) :=
  Directory.champion (fun u => z.rating P i j (z.sample P u)) z.s

theorem best_lt (z : Plan) (P : Prefixes) (i j : Nat) : z.best P i j < z.s :=
  (Directory.champion_spec z.sp _).1

theorem best_ok {z : Plan} {P : Prefixes} (h : z.Counts P) {i j : Nat}
    (hm : z.uncovered (z.want P) z.s i j = false) :
    let p := z.sample P (z.best P i j)
    z.good P i j p = true ∧ more z.D (z.rating P i j) (z.rating P i j p) < 3*z.B := by
  have hx : ∃ u < z.s, z.want P i j (z.sample P u) = true := by
    apply Classical.byContradiction
    intro hn
    have he := (z.missing (z.want P) z.s i j).mpr (by
      intro u hu
      exact Bool.eq_false_iff.mpr (fun he => hn ⟨u,hu,he⟩))
    rw [hm] at he; contradiction
  obtain ⟨u,hu,hp⟩ := hx
  intro p
  have hr : z.rating P i j (z.sample P u) ≤ z.rating P i j p :=
    (Directory.champion_spec z.sp (fun v => z.rating P i j (z.sample P v))).2 u hu
  obtain ⟨hg,ht⟩ := Bool.and_eq_true_iff.mp hp
  have ht' := of_decide_eq_true ht
  have he : z.rawScore P i j (z.sample P u) ≤ z.rating P i j p := by
    simpa [rawScore,rating,hg] using hr
  refine ⟨(rating_good h (z.sample_lt _ _)).mp (Nat.lt_of_lt_of_le ht'.1 he),?_⟩
  apply Nat.lt_of_le_of_lt _ ht'.2
  apply count_le
  intro k _ hk
  exact decide_eq_true (Nat.lt_of_le_of_lt he
    (Nat.lt_of_lt_of_le (of_decide_eq_true hk) (z.rating_le P i j k)))

end Plan
end RangeMode.Packed
