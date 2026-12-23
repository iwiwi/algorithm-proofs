module

public import Diameter.Grouped

@[expose] public section

/-!
# Binary searches

The predicate is charged on every call. A prefix of `true` values
is recovered with one evaluation per nonempty search interval.
-/

namespace Diameter

/-- Find the cut r in [a,a+s] using the predicate [i < r]. -/
def bisect (p : Nat → Meter Bool) (a s : Nat) : Meter Nat :=
  if h : s = 0 then ⟨a, 1⟩ else
    let m := s / 2
    let z := p (a+m)
    if z.out then
      (bisect p (a+m+1) (s-m-1)).add (z.work+1)
    else (bisect p a m).add (z.work+1)
termination_by s
decreasing_by all_goals omega

def depth (s : Nat) := s.log2 + 1

theorem depth_lt (s : Nat) : s < 2 ^ depth s := Nat.lt_log2_self

theorem depth_mono {s t : Nat} (h : s ≤ t) : depth s ≤ depth t :=
  by
    by_cases z : s = 0
    · subst s; simp [depth]
    exact Nat.succ_le_succ ((Nat.le_log2 (by omega : t ≠ 0)).mpr
      (Nat.le_trans (Nat.log2_self_le z) h))

theorem bisect_spec {p : Nat → Meter Bool} {a s r fee l : Nat}
    (small : s < 2^l) (lo : a ≤ r) (hi : r ≤ a+s)
    (serve : ∀ i, a ≤ i → i < a+s → ((p i).out = true ↔ i < r) ∧ (p i).work ≤ fee) :
    (bisect p a s).out = r ∧ (bisect p a s).work ≤ 1 + (fee+1)*l := by
  induction l generalizing a s with
  | zero =>
    simp at small
    have : s = 0 := by omega
    subst s
    rw [bisect]
    simp
    omega
  | succ l ih =>
    rw [bisect]
    split
    · simp only; omega
    · rw [Nat.pow_succ] at small
      obtain ⟨equiv,cost⟩ := serve (a+s/2) (by omega) (by omega)
      rw [Nat.mul_succ]
      dsimp only
      split
      · rename_i hit
        have := equiv.mp hit
        obtain ⟨eq,le⟩ := ih (a:=a+s/2+1) (s:=s-s/2-1) (by omega)
          (by omega) (by omega) (fun i li ui => serve i (by omega) (by omega))
        exact ⟨eq, by rw [Meter.add_work]; omega⟩
      · rename_i miss
        have : ¬ a+s/2 < r := fun h => miss (equiv.mpr h)
        obtain ⟨eq,le⟩ := ih (a:=a) (s:=s/2) (by omega)
          lo (by omega) (fun i li ui => serve i li (by omega))
        exact ⟨eq, by rw [Meter.add_work]; omega⟩

/-- A test for existence in a suffix gives a rightmost-hit search.
A row need not be feasible merely because both its neighbors are. -/
def selectLast (any : Nat → Meter Bool) (l k : Nat) : Meter Nat :=
  let r := bisect any l (k-l)
  ⟨if r.out = l then 0 else r.out,r.work+1⟩

theorem selectLast_spec {p : Nat → Bool} {any : Nat → Meter Bool} {l k fee : Nat}
    (le : l ≤ k)
    (oracle : ∀ i, l ≤ i → i < k →
      ((any i).out = true ↔ ∃ j, i ≤ j ∧ j < k ∧ p j = true) ∧ (any i).work ≤ fee) :
    Rightmost p l k (selectLast any l k).out ∧
      (selectLast any l k).work ≤ 2 + (fee+1)*depth (k-l) := by
  let r := max l (lastPass p k)
  have bound := lastPass_le p k
  have size : l+(k-l) = k := by omega
  have pos : l ≤ r := Nat.le_max_left _ _
  have hi : r ≤ k := Nat.max_le.mpr ⟨le,bound⟩
  obtain ⟨eq,time⟩ := bisect_spec (p:=any) (fee:=fee) (depth_lt (k-l)) pos
    (by omega) (by
      intro i li ui
      obtain ⟨ans,cost⟩ := oracle i li (by omega)
      refine ⟨ans.trans ?_,cost⟩
      dsimp [r]
      constructor
      · rintro ⟨j,low,b,h⟩
        have := lastPass_greatest b h
        omega
      · intro hr
        cases e : lastPass p k with
        | zero => omega
        | succ j => exact ⟨j,by omega,by omega,lastPass_pass e⟩)
  refine ⟨?_,by simp only [selectLast]; omega⟩
  simp only [selectLast,eq]
  split
  · refine ⟨Nat.zero_le _,by simp,?_⟩
    intro i li ik hit
    have h := lastPass_greatest ik hit
    have : lastPass p k ≤ r := Nat.le_max_right _ _
    omega
  · have id : lastPass p k = r := by unfold r at *; omega
    refine ⟨hi,?_,?_⟩
    · intro i hit
      exact ⟨by omega,lastPass_pass (id.trans hit)⟩
    intro i _ ik hit
    rw [←id]
    exact lastPass_greatest ik hit

/-- A fixed-charge service for a two-sided restriction of the rank range. -/
structure IntervalQuery (X : Type) where
  any : X → Nat → Nat → Meter Bool

namespace IntervalQuery
variable {X : Type}

def answer (q : IntervalQuery X) (low : Nat) (x : X) (k : Nat) :=
  selectLast (fun l => q.any x l k) low k

theorem answer_spec {q : IntervalQuery X} {p : Nat → Bool} {x : X} {l k fee : Nat}
    (le : l ≤ k)
    (check : ∀ i, l ≤ i → i < k →
      ((q.any x i k).out = true ↔ ∃ j, i ≤ j ∧ j < k ∧ p j = true) ∧
      (q.any x i k).work ≤ fee) :
    Rightmost p l k (q.answer l x k).out ∧
      (q.answer l x k).work ≤ 2 + (fee+1)*depth (k-l) := selectLast_spec le check

end IntervalQuery
end Diameter
