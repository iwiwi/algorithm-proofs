module

public import Sorting.Certificate
public import Sorting.Optimal

@[expose] public section

/-!
# A uniform, executable way to obtain optimal comparison trees

The geometric proof uses classical existence. Its finite target also
gives a uniform algorithm by complete search. All enumeration and pruning
are done using n alone. Neither a hidden order nor a real number is an
input to the tree constructor.

For very small n it is possible to run this algorithm. Its runtime and
memory requirements grow rapidly.
-/

namespace ExactSorting
open Sorting

variable {n h : ℕ} {xs : List (Rank n)} {t : SortTree n}

def queries (n : ℕ) : List (Pair n) := (List.finRange n).flatMap fun i =>
  (List.finRange n).filterMap fun j =>
    if h : i ≠ j then some ⟨i,j,h⟩ else none

theorem all_queries (q : Pair n) : q ∈ queries n := by
  refine List.mem_flatMap.mpr ⟨q.left,List.mem_finRange _,?_⟩
  exact List.mem_filterMap.mpr ⟨q.right,List.mem_finRange _,by simp [q.different]⟩

def orders (n : ℕ) := permsOfList (List.finRange n)

theorem all_orders (r : Rank n) : r ∈ orders n :=
  mem_permsOfList_of_mem fun _ _ => List.mem_finRange _

theorem distinct (n : ℕ) : (orders n).Nodup :=
  nodup_permsOfList (List.nodup_finRange n)

def side (xs : List (Rank n)) (q : Pair n) (b : Bool) :=
  xs.filter fun r => answer r q == b

@[simp] theorem mem_side {q : Pair n} {b : Bool} {r : Rank n} :
    r ∈ side xs q b ↔ r ∈ xs ∧ answer r q = b := by simp [side]

/-- The tree may be used on any order in the given list. -/
def Fits (h : ℕ) (xs : List (Rank n)) (t : SortTree n) :=
  t.height ≤ h ∧ ∀ r ∈ xs, t.run (answer r) = r

theorem Fits.capacity (ht : Fits h xs t) (hd : xs.Nodup) : xs.length ≤ 2^h := by
  have hs : xs ⊆ t.outputs := by
    intro r hr
    have hm := t.mem_outputs (answer r)
    rwa [ht.2 _ hr] at hm
  exact (hd.length_le_of_subset hs).trans
    (t.outputs_length.trans (Nat.pow_le_pow_right (by decide) ht.1))

theorem fork {q : Pair n} {a b : SortTree n} :
    Fits (h+1) xs (.ask q a b) ↔
    Fits h (side xs q true) a ∧ Fits h (side xs q false) b := by
  constructor
  · rintro ⟨ht,hr⟩
    change max a.height b.height + 1 ≤ h + 1 at ht
    rw [Nat.succ_le_succ_iff, max_le_iff] at ht
    refine ⟨⟨ht.1,?_⟩,⟨ht.2,?_⟩⟩
    · intro r hm
      obtain ⟨hm,he⟩ := mem_side.mp hm
      simpa only [Tree.run,he,ite_true] using hr _ hm
    · intro r hm
      obtain ⟨hm,he⟩ := mem_side.mp hm
      simpa only [Tree.run,he,Bool.false_eq_true,ite_false] using hr _ hm
  · rintro ⟨⟨ha,h₁⟩,⟨hb,h₂⟩⟩
    refine ⟨Nat.succ_le_succ (max_le ha hb),?_⟩
    intro r hr
    rw [Tree.run]
    cases he : answer r q
    · exact h₂ r (mem_side.mpr ⟨hr,he⟩)
    · exact h₁ r (mem_side.mpr ⟨hr,he⟩)

/-- Check the two information bounds before constructing either subtree. -/
def attempt (h : ℕ) (s : List (Rank n) → Option (SortTree n))
    (xs : List (Rank n)) (q : Pair n) : Option (SortTree n) :=
  let left := side xs q true
  let right := side xs q false
  if left.length ≤ 2^h ∧ right.length ≤ 2^h then do
    let a ← s left
    let b ← s right
    return .ask q a b
  else none

/-- More even splits are tried first. Completeness only uses the fact
that every possible comparison still occurs. -/
def candidates (xs : List (Rank n)) : List (Pair n) :=
  let weight := fun q =>
    let l := (side xs q true).length
    max l (xs.length - l)
  let scored := (queries n).map fun q => (q,weight q)
  (scored.mergeSort (fun a b => a.2 ≤ b.2)).map Prod.fst

theorem mem_candidates (q : Pair n) : q ∈ candidates xs := by
  simp only [candidates,List.mem_map,List.mem_mergeSort]
  exact ⟨_,⟨q,all_queries q,rfl⟩,rfl⟩

def search : ℕ → List (Rank n) → Option (SortTree n)
  | _, [] => some (.leaf (Equiv.refl _))
  | _, [x] => some (.leaf x)
  | 0, _ :: _ :: _ => none
  | k+1, x :: y :: zs =>
    (candidates (x :: y :: zs)).findSome? (attempt k (search k) (x :: y :: zs))

theorem attempt_sound {s : List (Rank n) → Option (SortTree n)} {q : Pair n}
    (ih : ∀ {zs u}, s zs = some u → Fits h zs u)
    (ht : attempt h s xs q = some t) : Fits (h+1) xs t := by
  simp only [attempt] at ht
  split at ht
  · cases ha : s (side xs q true) <;> simp [ha] at ht
    cases hb : s (side xs q false) <;> simp [hb] at ht
    subst t
    exact fork.mpr ⟨ih ha,ih hb⟩
  · contradiction

theorem sound (he : search h xs = some t) : Fits h xs t := by
  induction h generalizing xs t with
  | zero =>
    match xs with
    | [] | [_] => simp [search] at he; subst t; simp [Fits,Tree.run];rfl
    | _ :: _ :: _ => simp [search] at he
  | succ k ih =>
    match xs with
    | [] | [_] => simp [search] at he; subst t; simp [Fits,Tree.run];exact Nat.zero_le _
    | x :: y :: l =>
      rw [search] at he
      obtain ⟨_,q,_,_,hq,_⟩ := List.findSome?_eq_some_iff.mp he
      exact attempt_sound (fun e => ih e) hq

theorem complete (hd : xs.Nodup) (ht : Fits h xs t) : search h xs ≠ none := by
  induction h generalizing xs t with
  | zero =>
    have hu := ht.capacity hd
    match xs with
    | [] | [_] => simp [search]
    | _ :: _ :: _ => simp at hu
  | succ k ih =>
    match xs with
    | [] | [_] => simp [search]
    | x :: y :: l =>
      cases t with
      | leaf r =>
        have hu := (show Fits 0 _ _ from ⟨le_rfl,ht.2⟩).capacity hd
        simp at hu
      | ask q a b =>
        obtain ⟨ha,hb⟩ := fork.mp ht
        have h₁ : (side (x :: y :: l) q true).Nodup := hd.filter _
        have h₂ : (side (x :: y :: l) q false).Nodup := hd.filter _
        rw [search]
        intro hf
        have hx := List.findSome?_eq_none_iff.mp hf q (mem_candidates q)
        have hl := ha.capacity h₁
        have hr := hb.capacity h₂
        have hs := ih h₁ ha
        have ht := ih h₂ hb
        simp [attempt, hl, hr] at hx
        cases he : search k (side (x :: y :: l) q true)
        · contradiction
        · simp [he] at hx
          cases hf : search k (side (x :: y :: l) q false) with
          | none => exact ht hf
          | some t => exact hx t hf

theorem search_iff :
    search h (orders n) ≠ none ↔ S n ≤ h := by
  constructor
  · intro hs
    cases he : search h (orders n) with
    | none => contradiction
    | some t =>
      have ht := sound he
      exact (S_le (t := t) fun r => ht.2 r (all_orders r)).trans ht.1
  · intro hs
    obtain ⟨t,ht,hh⟩ := attained n
    exact complete (distinct n) (t := t) ⟨hh.le.trans hs,fun r _ => ht r⟩

/-- Try one more comparison each time. The outer loop is bounded by
the elementary excess estimate D n ≤ n. -/
def scan (xs : List (Rank n)) (h : ℕ) : ℕ → SortTree n
  | 0 => (search h xs).getD (.leaf (Equiv.refl _))
  | k+1 => match search h xs with
    | some t => t
    | none => scan xs (h+1) k

theorem scan_spec {k : ℕ} (hl : h ≤ S n) (hu : S n ≤ h+k) :
    let t := scan (orders n) h k
    Correct t ∧ t.height = S n := by
  induction k generalizing h with
  | zero =>
    have hf := search_iff.mpr hu
    cases e : search h (orders n) with
    | none => contradiction
    | some t =>
      have ht := sound e
      have hc : Correct t := fun r => ht.2 r (all_orders r)
      rw [scan,e]
      exact ⟨hc,le_antisymm (ht.1.trans hl) (S_le hc)⟩
  | succ k ih =>
    cases e : search h (orders n) with
    | none =>
      have hf : ¬ S n ≤ h := fun he => search_iff.mpr he e
      rw [scan,e]
      exact ih (by omega) (by omega)
    | some t =>
      have ht := sound e
      have hc : Correct t := fun r => ht.2 r (all_orders r)
      rw [scan,e]
      exact ⟨hc,le_antisymm (ht.1.trans hl) (S_le hc)⟩

def build (n : ℕ) : SortTree n := scan (orders n) (info n) n

theorem build_spec (n : ℕ) : Correct (build n) ∧ (build n).height = S n := by
  have hh : S n - info n ≤ n := D_le_n n
  exact scan_spec (info_le_S _) (by omega)

def solver (n : ℕ) : ComparisonSorting.Tree n := ComparisonSorting.translate (build n)

universe u

set_option exponentiation.threshold 5000

theorem optimal (n : ℕ) :
    ComparisonSorting.Sorts.{u} (solver n) ∧ (solver n).height = S n :=
  ⟨ComparisonSorting.translate_sorts (build_spec n).1,
    (ComparisonSorting.height_translate _).trans (build_spec n).2⟩

theorem all_n (n : ℕ) :
    ComparisonSorting.Sorts.{u} (solver n) ∧
    ((solver n).height:ℝ) ≤ Real.logb 2 (n.factorial:ℝ) + (n:ℝ)^(1-1/10^36 : ℝ) := by
  obtain ⟨t,ht,hb⟩ := uniform_sort n
  refine ⟨(optimal.{u} n).1,?_⟩
  rw [(optimal.{u} n).2]
  exact (Nat.cast_le.mpr (S_le ht)).trans hb

def sort {α : Type u} [LinearOrder α] (x : Fin n → α) : Equiv.Perm (Fin n) :=
  (solver n).run x

theorem sort_spec {α : Type u} [LinearOrder α] {x : Fin n → α}
    (hx : Function.Injective x) : StrictMono (fun i => x (sort x i)) :=
  (optimal.{u} n).1 x hx


/-- A computable code with the least possible number of bits. -/
def bits (n : ℕ) := FiniteSorting.bitsOf (build n)

theorem optimal_bits (n : ℕ) :
    FiniteSorting.Legal (bits n) ∧
      ∀ {h : ℕ} {c : (Fin n → Fin n) → Fin h → Bool},
        FiniteSorting.Legal c → (build n).height ≤ h :=
  ⟨FiniteSorting.legal_bits (build_spec n).1,
    fun hc => (build_spec n).2.le.trans (FiniteSorting.lower hc)⟩

theorem code_bound {R : ℕ} (hr : 1 ≤ R)
    (h : (D n:ℝ) ≤ (n:ℝ)^(1-1/(R:ℝ))) :
    FiniteSorting.Legal (bits n) ∧ ∀ m : ℕ, ((List.range n).map (fun i => i+1)).prod ≤ 2^m →
      ((build n).height - m)^R ≤ n^(R-1) := by
  refine ⟨(optimal_bits n).1,fun m hm => ?_⟩
  rw [(build_spec n).2]
  exact (FiniteSorting.excess_iff hr).mp h m hm

theorem certificate (n : ℕ) :
    let R := 10^36
    FiniteSorting.Legal (bits n) ∧ ∀ m : ℕ, ((List.range n).map (fun i => i+1)).prod ≤ 2^m →
      ((build n).height - m)^R ≤ n^(R-1) := by
  intro R
  apply code_bound (show 1 ≤ R by unfold R;exact Nat.one_le_pow _ _ (by decide))
  unfold R
  rw [Nat.cast_pow,Nat.cast_ofNat]
  exact uniform_excess n

end ExactSorting
