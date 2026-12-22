module

public import RangeMode.Search

@[expose] public section

/-! Threshold tables and the end-to-end query given a high-key test index.
The simplest table is dense. At fixed left endpoint and positive target f,
it stores the earliest prefix that attains f, and a witnessing key. -/

namespace RangeMode
namespace Threshold

/-- Shortest prefix with f copies of x. Return length + 1 when impossible.
    Implemented in preprocessing as an indexed occurrence-list lookup. -/
def reach (x : Nat) : Nat → List Nat → Nat
  | 0, _ => 0
  | _+1, [] => 1
  | f+1, y::ys => 1 + reach x (if y = x then f else f+1) ys

theorem reach_spec {x f r : Nat} {xs : List Nat} (hr : r ≤ xs.length) :
    reach x f xs ≤ r ↔ f ≤ (xs.take r).count x := by
  induction xs generalizing f r with
  | nil =>
    have he : r = 0 := by simpa using hr
    subst r
    cases f <;> simp [reach]
  | cons y ys ih =>
    cases f with
    | zero => simp [reach]
    | succ f =>
      cases r with
      | zero => simp [reach]
      | succ r =>
        have hr' : r ≤ ys.length := Nat.le_of_succ_le_succ hr
        by_cases eq : y = x
        · subst y
          simp only [reach, ↓reduceIte, List.take_succ_cons, List.count_cons_self]
          rw [Nat.add_comm 1, Nat.succ_le_succ_iff, Nat.succ_le_succ_iff, ih hr']
        · simp only [reach, eq, ↓reduceIte, List.take_succ_cons, List.count_cons_of_ne eq]
          rw [Nat.add_comm 1, Nat.succ_le_succ_iff, ih hr']

structure Hit where
  len : Nat
  key : Nat
deriving Repr

/-- One column is built by a right-to-left minimum scan. -/
def earliest (f : Nat) : List Nat → Hit
  | [] => ⟨1, 0⟩
  | x::xs =>
    let next := earliest f xs
    let t := reach x f (x::xs)
    if t ≤ next.len + 1 then ⟨t, x⟩ else ⟨next.len+1, next.key⟩

theorem earliest_spec {f r : Nat} {xs : List Nat} (pos : 0 < f) (hr : r ≤ xs.length) :
    let a := earliest f xs
    (a.len ≤ r → f ≤ (xs.take r).count a.key) ∧
    (∀ y, f ≤ (xs.take r).count y → a.len ≤ r) := by
  induction xs generalizing r with
  | nil =>
    have he : r = 0 := by simpa using hr
    subst r
    simp [earliest, Nat.ne_of_gt pos]
  | cons x xs ih =>
    cases r with
    | zero =>
      have hn : ¬reach x f (x::xs) ≤ 0 := by
        rw [reach_spec (Nat.zero_le _)]
        simp [Nat.ne_of_gt pos]
      simp [earliest]
      split <;> simp_all [Nat.ne_of_gt pos]
    | succ r =>
      have hx := reach_spec (x := x) (f := f) hr
      have hs := ih (Nat.le_of_succ_le_succ hr)
      dsimp at hs
      have hother : ∀ y, f ≤ ((x::xs).take (r+1)).count y →
          reach x f (x::xs) ≤ r+1 ∨ (earliest f xs).len ≤ r := by
        intro y hy
        by_cases he : x = y
        · subst y; exact Or.inl (hx.mpr hy)
        · exact Or.inr (hs.2 y (by simpa [List.count_cons_of_ne he] using hy))
      rw [earliest]
      dsimp only
      split
      · refine ⟨hx.mp, ?_⟩
        intro y hy
        have h := hother y hy
        dsimp
        omega
      · refine ⟨?_, ?_⟩
        · intro hg
          have hh := hs.1 (Nat.le_of_succ_le_succ hg)
          simp only [List.take_succ_cons, List.count_cons]
          omega
        · intro y hy
          have h := hother y hy
          dsimp
          omega

/-- t ranges over [0,2^g); the cell for t corresponds to f=t+1. -/
abbrev Row := Nat → Hit

def fails (row : Row) (g len i : Nat) : Work Bool :=
  ⟨decide (2^g ≤ i) || decide (len < (row i).len), 8⟩

def lookup (row : Row) (g len : Nat) : Work Nat :=
  let u := Search.boundary (fails row g len) g 0
  ⟨(row u.val).key, u.time + 8⟩

def column (xs : List Nat) (i : Nat) := earliest (i+1) xs

theorem lookup_spec {row : Row} {xs : List Nat} {g len : Nat}
    (hrow : ∀ i < 2^g, row i = column xs i)
    (hl : 0 < len) (hr : len ≤ xs.length) :
    let ans := (lookup row g len).val
    0 < (xs.take len).count ans ∧
    ∀ y, min (2^g) ((xs.take len).count y) ≤ (xs.take len).count ans := by
  have full : ∀ i < 2^g, ((row i).len ≤ len → i+1 ≤ (xs.take len).count (row i).key) ∧
      (∀ y, i+1 ≤ (xs.take len).count y → (row i).len ≤ len) := by
    intro i hi
    rw [hrow i hi]
    exact earliest_spec (Nat.succ_pos _) hr
  have hpos : 0 < 2^g := Nat.pow_pos (by decide)
  have h0 : (fails row g len 0).val = false := by
    have hn : xs.take len ≠ [] := by
      intro h
      have hlen := congrArg List.length h
      simp [Nat.min_eq_left hr] at hlen
      omega
    obtain ⟨x,hx,_⟩ := mode_exists _ hn
    have hx' := (full 0 hpos).2 x (List.count_pos_iff.mpr hx)
    simp [fails, Nat.not_le.mpr hpos, Nat.not_lt.mpr hx']
  have hu : (fails row g len (0+2^g)).val = true := by simp [fails]
  have spec := Search.boundary_spec h0 hu
  dsimp at spec
  rw [Nat.zero_add] at spec
  let i := (Search.boundary (fails row g len) g 0).val
  have hi : i < 2^g := spec.2.1
  have ha : (row i).len ≤ len := by
    have hx : (fails row g len i).val = false := spec.2.2.1
    simpa [fails, Nat.not_le.mpr hi] using hx
  have hb := (full i hi).1 ha
  change 0 < (xs.take len).count (row i).key ∧ _
  refine ⟨Nat.lt_of_lt_of_le (Nat.succ_pos _) hb, ?_⟩
  intro y
  apply Nat.le_trans _ hb
  by_cases he : i+1 < 2^g
  · have hs : (fails row g len (i+1)).val = true := spec.2.2.2
    have ht : len < (row (i+1)).len := by simpa [fails, Nat.not_le.mpr he] using hs
    have hny : ¬ i+1+1 ≤ (xs.take len).count y :=
      fun h => Nat.not_le.mpr ht ((full (i+1) he).2 y h)
    omega
  · omega

theorem lookup_time (row : Row) (g len : Nat) :
    (lookup row g len).time ≤ g * 18 + 10 := by
  have hb := Search.boundary_time (test := fails row g len) (T := 8)
    (fun i => Nat.le_refl _) g 0
  dsimp [lookup]
  omega

end Threshold
end RangeMode
