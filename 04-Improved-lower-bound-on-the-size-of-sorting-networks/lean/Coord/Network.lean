module

-- Adapted from ButterflyBarrierLB, SortForge (MIT, copyright 2026 totomanov).
-- Pinned provenance and license in THIRD_PARTY.md.
public import Coord.Rat

@[expose] public section
namespace ButterflyBarrierLB

open SplinePotential

/-! ### Part 1: Comparator Networks, Sorting, Collisions, and Finite Rational Sums -/

structure CE (n : Nat) where
  lo : Fin n
  hi : Fin n
  deriving DecidableEq, Repr

abbrev Net (n : Nat) := List (CE n)

def CE.applyBool {n : Nat} (c : CE n) (v : Fin n → Bool) : Fin n → Bool :=
  fun w =>
    if w = c.lo then (v c.lo && v c.hi)
    else if w = c.hi then (v c.lo || v c.hi)
    else v w

def applyNet {n : Nat} : Net n → (Fin n → Bool) → (Fin n → Bool)
  | [], v => v
  | c :: cs, v => applyNet cs (c.applyBool v)

def IsSorted {n : Nat} (v : Fin n → Bool) : Prop :=
  ∀ i j : Fin n, i.val ≤ j.val → v i = true → v j = true

def Sorts (n : Nat) (net : Net n) : Prop :=
  ∀ v : Fin n → Bool, IsSorted (applyNet net v)

def collisions {n : Nat} : Net n → (Fin n → Bool) → Nat
  | [], _ => 0
  | c :: cs, v => (if v c.lo ≠ v c.hi then 1 else 0) + collisions cs (c.applyBool v)

def countOnes {n : Nat} (v : Fin n → Bool) : Nat :=
  (List.finRange n).foldr (fun i acc => (if v i then 1 else 0) + acc) 0

def sumListRat {α : Type} (f : α → Rat) : List α → Rat
  | [] => 0
  | a :: as => f a + sumListRat f as

def sumFinRat {n : Nat} (f : Fin n → Rat) : Rat :=
  sumListRat f (List.finRange n)

def indBool (b : Bool) : Rat := if b then 1 else 0

theorem sumListRat_const {α : Type} (c : Rat) (l : List α) :
    sumListRat (fun _ => c) l = (l.length : Rat) * c := by
  induction l with
  | nil => simp [sumListRat]
  | cons _ xs ih =>
    simp only [sumListRat, List.length_cons, Rat.natCast_add, ih]
    grind

theorem sumFinRat_const {n : Nat} (c : Rat) :
    sumFinRat (n := n) (fun _ => c) = (n : Rat) * c := by
  unfold sumFinRat
  rw [sumListRat_const, List.length_finRange]

theorem sumListRat_add {α : Type} (f g : α → Rat) (l : List α) :
    sumListRat (fun a => f a + g a) l = sumListRat f l + sumListRat g l := by
  induction l with
  | nil => simp [sumListRat]; grind
  | cons _ xs ih => simp only [sumListRat, ih]; grind

theorem sumFinRat_add {n : Nat} (f g : Fin n → Rat) :
    sumFinRat (fun i => f i + g i) = sumFinRat f + sumFinRat g :=
  sumListRat_add f g (List.finRange n)

theorem sumListRat_sub {α : Type} (f g : α → Rat) (l : List α) :
    sumListRat (fun a => f a - g a) l = sumListRat f l - sumListRat g l := by
  induction l with
  | nil => simp [sumListRat]; grind
  | cons _ xs ih => simp only [sumListRat, ih]; grind

theorem sumFinRat_sub {n : Nat} (f g : Fin n → Rat) :
    sumFinRat (fun i => f i - g i) = sumFinRat f - sumFinRat g :=
  sumListRat_sub f g (List.finRange n)

theorem sumListRat_mul_left {α : Type} (c : Rat) (f : α → Rat) (l : List α) :
    sumListRat (fun a => c * f a) l = c * sumListRat f l := by
  induction l with
  | nil => simp [sumListRat]
  | cons _ xs ih => simp only [sumListRat, ih]; grind

theorem sumFinRat_mul_left {n : Nat} (c : Rat) (f : Fin n → Rat) :
    sumFinRat (fun i => c * f i) = c * sumFinRat f :=
  sumListRat_mul_left c f (List.finRange n)

theorem sumListRat_mono {α : Type} (f g : α → Rat) (l : List α) (h : ∀ a ∈ l, f a ≤ g a) :
    sumListRat f l ≤ sumListRat g l := by
  induction l with
  | nil => simp [sumListRat]
  | cons x xs ih =>
    simp only [sumListRat]
    have h1 := h x (List.mem_cons_self ..)
    have h2 := ih fun a ha => h a (List.mem_cons_of_mem x ha)
    grind

theorem sumFinRat_mono {n : Nat} (f g : Fin n → Rat) (h : ∀ i, f i ≤ g i) :
    sumFinRat f ≤ sumFinRat g :=
  sumListRat_mono f g (List.finRange n) fun i _ => h i

theorem sumListRat_congr {α : Type} (f g : α → Rat) (l : List α) (h : ∀ a ∈ l, f a = g a) :
    sumListRat f l = sumListRat g l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumListRat, h x (List.mem_cons_self ..), ih fun a ha => h a (List.mem_cons_of_mem x ha)]

theorem sumFinRat_congr {n : Nat} (f g : Fin n → Rat) (h : ∀ i, f i = g i) :
    sumFinRat f = sumFinRat g :=
  sumListRat_congr f g (List.finRange n) fun i _ => h i

theorem sumFinRat_split_one {n : Nat} (o : Fin n) (f : Fin n → Rat) :
    sumFinRat f = f o + sumFinRat (fun i => if i = o then 0 else f i) := by
  suffices ∀ l : List (Fin n), l.Nodup → o ∈ l →
      sumListRat f l = f o + sumListRat (fun i => if i = o then 0 else f i) l from
    this _ (List.nodup_finRange n) (List.mem_finRange o)
  intro l; induction l with
  | nil => intro _ h; cases h
  | cons x xs ih =>
    intro hnd hmem
    rcases List.nodup_cons.mp hnd with ⟨hxnot, hxs⟩
    simp only [sumListRat]
    by_cases hxo : x = o
    · subst hxo; simp only [↓reduceIte]
      have hrest : sumListRat f xs = sumListRat (fun i => if i = x then 0 else f i) xs :=
        sumListRat_congr _ _ xs fun y hy => by
          have hne : y ≠ x := fun heq => hxnot (heq ▸ hy)
          simp [hne]
      rw [hrest]; grind
    · simp only [hxo, ↓reduceIte]
      have hmem' : o ∈ xs := (List.mem_cons.mp hmem).resolve_left (Ne.symm hxo)
      rw [ih hxs hmem']; grind

theorem sumFinRat_split_two {n : Nat} (a b : Fin n) (hab : a ≠ b) (f : Fin n → Rat) :
    sumFinRat f = f a + f b + sumFinRat (fun i => if i = a ∨ i = b then 0 else f i) := by
  rw [sumFinRat_split_one a f, sumFinRat_split_one b (fun i => if i = a then 0 else f i)]
  simp only [Ne.symm hab, ↓reduceIte]
  have hfn : (fun i => if i = b then (0 : Rat) else if i = a then 0 else f i) =
      (fun i => if i = a ∨ i = b then 0 else f i) := by
    funext i; by_cases ha : i = a <;> by_cases hb : i = b <;> simp [ha, hb]
  rw [hfn]; grind

theorem countOnes_eq_sumFinRat {n : Nat} (v : Fin n → Bool) :
    (countOnes v : Rat) = sumFinRat (fun i => indBool (v i)) := by
  suffices ∀ l : List (Fin n),
      ((l.foldr (fun i acc => (if v i then 1 else 0) + acc) 0 : Nat) : Rat) =
      sumListRat (fun i => indBool (v i)) l from this (List.finRange n)
  intro l; induction l with
  | nil => simp [sumListRat]
  | cons x xs ih =>
    simp only [List.foldr_cons, Rat.natCast_add, ih, sumListRat, indBool]
    cases v x <;> simp

theorem countOnes_le {n : Nat} (v : Fin n → Bool) : countOnes v ≤ n := by
  suffices ∀ l : List (Fin n),
      l.foldr (fun i acc => (if v i then 1 else 0) + acc) 0 ≤ l.length by
    have := this (List.finRange n); rwa [List.length_finRange] at this
  intro l; induction l with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    simp only [List.foldr_cons, List.length_cons]
    cases v x <;> simp <;> omega

theorem countOnes_ce {n : Nat} (c : CE n) (v : Fin n → Bool) :
    countOnes (c.applyBool v) = countOnes v := by
  have hrat : (countOnes (c.applyBool v) : Rat) = (countOnes v : Rat) := by
    rw [countOnes_eq_sumFinRat, countOnes_eq_sumFinRat]
    by_cases hdeg : c.lo = c.hi
    · apply sumFinRat_congr; intro i
      simp only [CE.applyBool, hdeg]
      by_cases hi : i = c.hi <;> simp [hi]
    · rw [sumFinRat_split_two c.lo c.hi hdeg (fun i => indBool (c.applyBool v i)),
          sumFinRat_split_two c.lo c.hi hdeg (fun i => indBool (v i))]
      have hrest : sumFinRat (fun i => if i = c.lo ∨ i = c.hi then 0 else indBool (c.applyBool v i)) =
          sumFinRat (fun i => if i = c.lo ∨ i = c.hi then 0 else indBool (v i)) := by
        apply sumFinRat_congr; intro i
        by_cases h : i = c.lo ∨ i = c.hi
        · simp [h]
        · have h1 : i ≠ c.lo := fun e => h (Or.inl e)
          have h2 : i ≠ c.hi := fun e => h (Or.inr e)
          simp [CE.applyBool, h1, h2]
      rw [hrest]
      simp only [CE.applyBool, Ne.symm hdeg, ↓reduceIte, indBool]
      cases v c.lo <;> cases v c.hi <;> simp <;> grind
  exact Rat.natCast_inj.mp hrat

theorem countOnes_applyNet {n : Nat} (net : Net n) (v : Fin n → Bool) :
    countOnes (applyNet net v) = countOnes v := by
  induction net generalizing v with
  | nil => rfl
  | cons c cs ih => exact (ih (c.applyBool v)).trans (countOnes_ce c v)

theorem sorted_iff_countOnes {n : Nat} {v : Fin n → Bool} (hs : IsSorted v) (i : Fin n) :
    v i = true ↔ n ≤ i.val + countOnes v := by
  -- Count ones in `l` with `j.val < k` vs `j.val ≥ k`
  have hsplit : ∀ (k : Nat) (hk : k ≤ n),
      (∀ j : Fin n, j.val < k → v j = false) → (∀ j : Fin n, k ≤ j.val → v j = true) →
      countOnes v = n - k := by
    intro k hk hlo hhi
    have hcount : ∀ m : Nat, m ≤ n →
        ((List.finRange n).take m).foldr (fun j acc => (if v j then 1 else 0) + acc) 0 =
          if m ≤ k then 0 else m - k := by
      intro m hm; induction m with
      | zero => simp
      | succ r ihr =>
        have htake : (List.finRange n).take (r + 1) = (List.finRange n).take r ++ [⟨r, by omega⟩] := by
          rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using (show r < n by omega))]
          simp [List.getElem_finRange]
        have hfold_app : ∀ (l : List (Fin n)) (a : Fin n),
            (l ++ [a]).foldr (fun j acc => (if v j then 1 else 0) + acc) 0 =
            l.foldr (fun j acc => (if v j then 1 else 0) + acc) 0 + (if v a then 1 else 0) := by
          intro l a; induction l with
          | nil => simp
          | cons z zs ihz => simp only [List.cons_append, List.foldr_cons, ihz]; omega
        rw [htake, hfold_app, ihr (by omega)]
        by_cases hrk : r < k
        · have hf := hlo ⟨r, by omega⟩ (by show r < k; exact hrk)
          simp only [hf, Bool.false_eq_true, ↓reduceIte]
          split <;> split <;> omega
        · have ht := hhi ⟨r, by omega⟩ (by show k ≤ r; omega)
          simp only [ht, ↓reduceIte]
          split <;> split <;> omega
    have hfull := hcount n (Nat.le_refl n)
    rw [List.take_of_length_le (Nat.le_of_eq (@List.length_finRange n))] at hfull
    unfold countOnes; rw [hfull]
    by_cases hnk : n ≤ k <;> simp [hnk] <;> omega
  -- Find first `true` index (or `n` if none)
  let firstTrue : Nat → Nat := fun m =>
    ((List.finRange n).take m).foldr (fun j acc => if v j then j.val else acc) n
  have hft : ∃ k : Nat, k ≤ n ∧ (∀ j : Fin n, j.val < k → v j = false) ∧ (∀ j : Fin n, k ≤ j.val → v j = true) := by
    suffices ∀ m : Nat, m ≤ n →
        (∃ k : Nat, k ≤ m ∧ (∀ j : Fin n, j.val < k → v j = false) ∧
          (∀ j : Fin n, k ≤ j.val → j.val < m → v j = true)) by
      rcases this n (Nat.le_refl n) with ⟨k, hkn, hlo, hhi⟩
      exact ⟨k, hkn, hlo, fun j hj => hhi j hj j.isLt⟩
    intro m hm; induction m with
    | zero => exact ⟨0, Nat.le_refl 0, fun _ h => absurd h (by omega), fun _ _ h => absurd h (by omega)⟩
    | succ r ihr =>
      rcases ihr (by omega) with ⟨k, hkr, hlo, hhi⟩
      by_cases hvr : v ⟨r, by omega⟩ = true
      · by_cases hk_eq : k = r
        · exact ⟨r, by omega, fun j hj => hlo j (by omega), fun j hj1 hj2 => by
            by_cases hjr : j.val = r
            · have : j = ⟨r, by omega⟩ := Fin.ext hjr; rw [this]; exact hvr
            · exact hhi j (by omega) (by omega)⟩
        · exact ⟨k, by omega, hlo, fun j hj1 hj2 => by
            by_cases hjr : j.val = r
            · have : j = ⟨r, by omega⟩ := Fin.ext hjr; rw [this]; exact hvr
            · exact hhi j hj1 (by omega)⟩
      · have hvf : v ⟨r, by omega⟩ = false := by cases h : v ⟨r, by omega⟩ <;> simp_all
        have hlo' : ∀ j : Fin n, j.val < r + 1 → v j = false := by
          intro j hj
          cases hvj : v j
          · rfl
          · exfalso
            have ht := hs j ⟨r, by omega⟩ (by show j.val ≤ r; omega) hvj
            rw [hvf] at ht; cases ht
        exact ⟨r + 1, Nat.le_refl _, hlo', fun _ hj1 hj2 => absurd hj2 (by omega)⟩
  rcases hft with ⟨k, hkn, hlo, hhi⟩
  have hc := hsplit k hkn hlo hhi
  rw [hc]
  constructor
  · intro hvi
    by_cases hlt : i.val < k
    · have hf := hlo i hlt; rw [hf] at hvi; cases hvi
    · omega
  · intro hge
    exact hhi i (by omega)

/-- On two sorted binary vectors `u, v`, the Hamming distance equals `|countOnes u - countOnes v|`. -/
theorem sorted_hamming_sq {n : Nat} {u v : Fin n → Bool} (hu : IsSorted u) (hv : IsSorted v) :
    (sumFinRat (fun j => indBool (u j != v j))) * (sumFinRat (fun j => indBool (u j != v j))) =
    ((countOnes u : Rat) - (countOnes v : Rat)) * ((countOnes u : Rat) - (countOnes v : Rat)) := by
  have h1 : ∀ a b : Fin n → Bool, IsSorted a → IsSorted b → countOnes a ≤ countOnes b →
      sumFinRat (fun j => indBool (a j != b j)) = (countOnes b : Rat) - (countOnes a : Rat) := by
    intro a b ha hb hle
    have hdiff : ∀ j : Fin n, indBool (a j != b j) = indBool (b j) - indBool (a j) := by
      intro j
      have hia := sorted_iff_countOnes ha j
      have hib := sorted_iff_countOnes hb j
      cases haj : a j <;> cases hbj : b j
      · simp [indBool]; grind
      · simp [indBool]; grind
      · exfalso
        have h1 := hia.mp haj
        have h2 := hib.mpr (by omega)
        rw [hbj] at h2; cases h2
      · simp [indBool]; grind
    rw [sumFinRat_congr _ _ hdiff, sumFinRat_sub, ← countOnes_eq_sumFinRat, ← countOnes_eq_sumFinRat]
  by_cases hle : countOnes u ≤ countOnes v
  · rw [h1 u v hu hv hle]; grind
  · have hsym : sumFinRat (fun j => indBool (u j != v j)) = sumFinRat (fun j => indBool (v j != u j)) :=
      sumFinRat_congr _ _ fun j => by cases u j <;> cases v j <;> rfl
    rw [hsym, h1 v u hv hu (by omega)]

end ButterflyBarrierLB
