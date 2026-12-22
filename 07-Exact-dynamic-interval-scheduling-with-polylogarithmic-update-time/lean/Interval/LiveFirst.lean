module

public import Interval.LiveLocate

@[expose] public section

namespace Interval.Live
open Direct
open Retention Fast
variable {τ : Domain}

namespace Locator

variable {X : Times τ} {p : Pool} {s : Locator τ} {x z : Point τ}

/-- Fill the star at x by one search in the prefix locator. -/
def lookup (s : Locator τ) (x : Point τ) : Value τ :=
  match (find x s).1 with
  | none => ⟨0,x⟩
  | some u => ⟨1,u⟩

theorem Holds.lookup_ok (h : Holds X false p s) (ok : x.Ok X) :
    Direct.Represents X x (lookup s x) (firstJob p (x.val X)) := by
  obtain ⟨eq,safe⟩ := h.find_ok ok
  simp only [first,key,Bool.false_eq_true,ite_false] at eq
  unfold lookup firstJob
  cases a : (find x s).1 <;> rw [a] at eq safe <;>
    cases b : p.find? (fun i => decide (x.val X ≤ i.l)) <;> rw [b] at eq
  · exact ⟨rfl,ok,fun _ => rfl,by simp⟩
  · contradiction
  · contradiction
  · rename_i k i
    have real := safe k rfl
    exact ⟨Out.ext rfl (Option.some.inj eq),real.low.ok,by simp,fun _ => real⟩

theorem first_one {b y : Nat} (ord : Sorted p) :
    Beyond 1 y (firstJob p b) ↔ ∀ i ∈ p, i.r < y → i.l < b := by
  induction p with
  | nil => simp [firstJob,Beyond]
  | cons i p ih =>
    obtain ⟨hd,tl⟩ := List.pairwise_cons.mp ord
    by_cases yes : b ≤ i.l
    · simp [firstJob,yes,Beyond]
      constructor
      · intro hy
        exact ⟨fun h => False.elim (by omega),fun j m h => False.elim (by have := hd j m; omega)⟩
      · intro r
        apply Nat.le_of_not_gt
        intro bad
        exact (Nat.not_lt.mpr yes) (r.1 (by omega))
    · have skip : firstJob (i::p) b = firstJob p b := by simp [firstJob,yes]
      rw [skip,ih tl,List.forall_mem_cons]
      exact (and_iff_right (fun _ => by omega)).symm

theorem first_zero {b y : Nat} :
    Beyond 0 y (firstJob p b) ↔ (∀ i ∈ p, i.l < b) ∧ y ≤ b := by
  unfold firstJob
  cases e : p.find? (fun i => decide (b ≤ i.l)) with
  | none =>
    have none : ∀ i ∈ p, i.l < b := by simpa using! (List.find?_eq_none.mp e)
    simp [Beyond]; exact fun _ => none
  | some i =>
    have m := List.mem_of_find?_eq_some e
    have yes := List.find?_some e
    simp only [decide_eq_true_eq] at yes
    exact iff_of_false (by simp [Beyond]) fun h => (Nat.not_lt.mpr yes) (h.1 i m)

/-- Search within the tagged suffix. The first tag itself is located
in the AVL page independently. -/
def tailSearch (s : Locator τ) (k : Nat) (z : Point τ) :=
  if k = 0 then later s.limit z else (before z s).1

theorem Holds.suffix (h : Holds X false p s) (ord : Sorted p)
    {k : Nat} (small : k ≤ 1) (ok : z.Low X) :
    (tailSearch s k z).Low X ∧ ∀ x, (tailSearch s k z).val X ≤ x ↔
      Beyond k (z.val X) (firstJob p x) := by
  have top := h.maximum
  rcases Nat.eq_zero_or_pos k with rfl | pos
  · have r := later_ok top.1 ok
    refine ⟨r.1,fun x => ?_⟩
    rw [tailSearch,ite_eq_left rfl,r.2,Nat.max_le,top.2,first_zero]
    rfl
  · have one : k = 1 := by omega
    subst k
    have r := h.before_ok ok.ok
    refine ⟨r.1,fun x => ?_⟩
    rw [tailSearch,ite_eq_right (by decide),r.2,first_one ord]
    rfl

theorem any_iff (p : Pool) (x : Nat) :
    0 < (scan p x).count ↔ ∃ i ∈ p, x ≤ i.l := by
  induction p with
  | nil => simp [scan]
  | cons i p ih =>
    simp only [scan]
    split
    next yes => simp [Out.add,yes]; omega
    next no => simp [ih,no]

theorem high_iff (p : Pool) :
    Retention.high p ↔
      (first false p 0).any (fun r => (first false p r).isSome) = true := by
  cases p with
  | nil => simp [Retention.high,scan,first]
  | cons i p =>
    have eq : Retention.high (i::p) ↔ 0 < (scan p i.r).count := by
      simp only [Retention.high,scan,Nat.zero_le,ite_true,Out.add]
      omega
    rw [eq,any_iff]
    simp [first,key,List.find?_isSome,Nat.not_le.mpr i.pos]

def tall (s : Locator τ) : Bool :=
  (find .bot s).1.any (fun r => (find r s).1.isSome)

def tallCost (s : Locator τ) : Nat :=
  let t := find .bot s
  t.2 + match t.1 with
    | some r => (find r s).2
    | none => 0

theorem tall_bound (s : Locator τ) : tallCost s ≤ 2*(s.depth+1) := by
  have := find_time s .bot
  unfold tallCost
  dsimp only
  split
  next r _ => have := find_time s r; omega
  · omega

theorem Holds.tall_iff (h : Holds X false p s) : s.tall = true ↔ Retention.high p := by
  obtain ⟨eq,safe⟩ := h.find_ok (x := .bot) True.intro
  rw [Point.val] at eq
  rw [tall,high_iff,← eq]
  cases e : (find .bot s).1 with
  | none => rfl
  | some r =>
    have found := h.find_ok (safe r e).low.ok
    simp [← found.1]

end Locator
end Interval.Live
