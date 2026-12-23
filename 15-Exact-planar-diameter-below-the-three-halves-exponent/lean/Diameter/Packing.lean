module

public import Diameter.Facial

@[expose] public section

/-!
# Counting exceptions by pairs of rows

Every ordered pair of rows can pay for two exceptional intervals.
A nonmonotone pair of frequently occurring normalized profiles gives
a full Cartesian product of paying pairs in a single interval.
-/

namespace Diameter

open Planar.Credit Planar.QCircuit

structure Segment where
  lo : Nat
  hi : Nat
  order : lo ≤ hi
  deriving DecidableEq

namespace Segment

def In (I : Segment) (i : Nat) := I.lo ≤ i ∧ i ≤ I.hi
def Inner (I : Segment) (i : Nat) := I.lo < i ∧ i < I.hi
def Rising (I : Segment) (d : Nat → Int) :=
  ∀ i j, I.lo ≤ i → i ≤ j → j ≤ I.hi → d i ≤ d j
def Falling (I : Segment) (d : Nat → Int) :=
  ∀ i j, I.lo ≤ i → i ≤ j → j ≤ I.hi → d j ≤ d i
def Turns (I : Segment) (d : Nat → Int) := ¬ (I.Rising d ∨ I.Falling d)

theorem ends_rise {I : Segment} {d : Nat → Int} (ok : ¬ I.Turns d)
    (ends : d I.lo ≤ d I.hi) : I.Rising d := by
  unfold Turns at ok
  rcases Classical.byContradiction (fun h => ok h) with r | f
  · exact r
  intro i j a b c
  have := f I.lo i (Nat.le_refl _) a (by omega)
  have := f j I.hi (by omega) c (Nat.le_refl _)
  omega

theorem fixed_by_ends {I : Segment} {d : Nat → Int} (ok : ¬ I.Turns d)
    (ends : d I.lo = d I.hi) {i : Nat} (h : I.In i) : d i = d I.lo := by
  have r := ends_rise ok (Int.le_of_eq ends)
  have := r I.lo i (Nat.le_refl _) h.1 h.2
  have := r i I.hi h.1 h.2 (Nat.le_refl _)
  omega

end Segment

theorem has_minimum (d : Nat → Int) (m : Nat) (pos : 0 < m) :
    ∃ p, p < m ∧ ∀ i, i < m → d p ≤ d i := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h : m = 0
    · exact ⟨0, by omega, fun i hi => Int.le_of_eq (congrArg d (by omega))⟩
    obtain ⟨p, hp, good⟩ := ih (by omega)
    by_cases end_le : d m ≤ d p
    · refine ⟨m, by omega, fun i hi => ?_⟩
      by_cases e : i = m
      · exact Int.le_of_eq (congrArg d e.symm)
      exact Int.le_trans end_le (good i (by omega))
    · refine ⟨p, by omega, fun i hi => ?_⟩
      by_cases e : i = m
      · subst i; omega
      exact good i (by omega)

theorem Nonalternating.neg {m : Nat} {d : Nat → Int} (na : Nonalternating d m) :
    Nonalternating (fun i => -d i) m := by
  intro a b c e ab bc ce em t h
  have := na a b c e ab bc ce em (-t-1)
  dsimp only at h
  omega

theorem turns_hit_ordered {m p q : Nat} {d : Nat → Int} {I : Segment}
    (na : Nonalternating d m) (pq : p ≤ q) (qm : q < m)
    (low : ∀ i, i < m → d p ≤ d i) (high : ∀ i, i < m → d i ≤ d q)
    (inside : I.hi < m) (turns : I.Turns d) : I.Inner p ∨ I.Inner q := by
  apply Classical.byContradiction
  intro avoid
  unfold Segment.Inner at avoid
  apply turns
  by_cases left : I.hi ≤ p
  · right
    intro i j a b c
    have := na i j p q b (by omega) pq qm (d i)
    have := low i (by omega)
    have := high j (by omega)
    omega
  by_cases right : q ≤ I.lo
  · right
    intro i j a b c
    have := na p q i j pq (by omega) b (by omega) (d i)
    have := low i (by omega)
    have := high j (by omega)
    omega
  left
  intro i j a b c
  have := na p i j q (by omega) b (by omega) qm (d j)
  have := low j (by omega)
  have := high i (by omega)
  omega

theorem turning_points {m : Nat} {d : Nat → Int} (na : Nonalternating d m)
    (pos : 0 < m) :
    ∃ p q, ∀ I : Segment, I.hi < m → I.Turns d → I.Inner p ∨ I.Inner q := by
  obtain ⟨p, hp, l⟩ := has_minimum d m pos
  obtain ⟨q, hq, h⟩ := has_minimum (fun i => -d i) m pos
  refine ⟨p, q, fun I top bad => ?_⟩
  by_cases pq : p ≤ q
  · exact turns_hit_ordered na pq hq l (fun i hi => Int.neg_le_neg_iff.mp (h i hi)) top bad
  apply Or.symm
  apply turns_hit_ordered na.neg (by omega : q ≤ p) hp h
    (fun i hi => Int.neg_le_neg (l i hi)) top
  rintro (a | b)
  · exact bad (.inr fun i j u v w => Int.neg_le_neg_iff.mp (a i j u v w))
  · exact bad (.inl fun i j u v w => Int.neg_le_neg_iff.mp (b i j u v w))

open scoped Classical

/-- A proposition used only in a mathematical count. -/
noncomputable def mark (p : Prop) := if p then 1 else 0

theorem mark_le {p q : Prop} (imp : p → q) : mark p ≤ mark q := by
  by_cases h : p
  · simp [mark, h, imp h]
  · simp [mark, h]

def Spaced (blocks : List Segment) := blocks.Pairwise (fun I J => I.hi < J.lo)

theorem one_hit {blocks : List Segment} (space : Spaced blocks) (p : Nat) :
    total (fun I => mark (I.Inner p)) blocks ≤ 1 := by
  induction blocks with
  | nil => exact Nat.zero_le _
  | cons I rest ih =>
    obtain ⟨before, inside⟩ := List.pairwise_cons.mp space
    rw [total]
    by_cases hit : I.Inner p
    · have zero : ∀ J ∈ rest, mark (J.Inner p) = 0 := by
        intro J mem
        have := before J mem
        have nh : ¬J.Inner p := by unfold Segment.Inner at *; omega
        simp [mark,nh]
      rw [total_zero _ _ zero]
      simp [mark,hit]
    · simpa [mark, hit] using ih inside

theorem pair_count {blocks : List Segment} {m : Nat} {d : Nat → Int}
    (space : Spaced blocks) (within : ∀ I ∈ blocks, I.hi < m)
    (na : Nonalternating d m) (pos : 0 < m) :
    total (fun I => mark (I.Turns d)) blocks ≤ 2 := by
  obtain ⟨p, q, points⟩ := turning_points na pos
  refine Nat.le_trans (total_le blocks _ (fun I => mark (I.Inner p) + mark (I.Inner q)) ?_) ?_
  · intro I mem
    by_cases turn : I.Turns d
    · rcases points I (within I mem) turn with a | b
      · simp [mark,turn,a]
      · simp [mark,turn,b]
    · simp [mark,turn]
  rw [total_add]
  exact Nat.add_le_add (one_hit space p) (one_hit space q)

variable {X : Type}

def diff (v : X → Nat → Int) (x y : X) (i : Nat) := v x i - v y i

def SameType (I : Segment) (v : X → Nat → Int) (x y : X) :=
  ∀ i, I.In i → v x i - v x I.lo = v y i - v y I.lo

theorem turn_type {I : Segment} {v : X → Nat → Int} {x y a b : X}
    (h : I.Turns (diff v x y)) (xa : SameType I v x a) (yb : SameType I v y b) :
    I.Turns (diff v a b) := by
  have transfer (i j) (hi : I.In i) (hj : I.In j) :
      diff v a b i ≤ diff v a b j → diff v x y i ≤ diff v x y j := by
    have := xa i hi
    have := xa j hj
    have := yb i hi
    have := yb j hj
    unfold diff
    omega
  rintro (r | f)
  · apply h
    left
    intro i j lo ij hi
    exact transfer i j ⟨lo, by omega⟩ ⟨by omega, hi⟩ (r i j lo ij hi)
  · apply h
    right
    intro i j lo ij hi
    exact transfer j i ⟨by omega, hi⟩ ⟨lo, by omega⟩ (f i j lo ij hi)

end Diameter
