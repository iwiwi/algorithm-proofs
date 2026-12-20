module

-- Adapted from SplitPriceCoupling, SortForge (MIT, copyright 2026 totomanov).
-- Pinned provenance and license in THIRD_PARTY.md.
public import Coord.SplitPriceProb

@[expose] public section

namespace SplitPriceCoupling

open SplinePotential ButterflyBarrierLB SplitPriceProb

def thresh (a : Nat) (x : Fin 46700000000000000000000) : Bool := decide (46700000000000000000000 - a ≤ x.val)
def revSeed (x : Fin 46700000000000000000000) : Fin 46700000000000000000000 := ⟨46699999999999999999999 - x.val, by omega⟩

theorem thresh_mono (a : Nat) {x y : Fin 46700000000000000000000} (hxy : x ≤ y) :
    indBool (thresh a x) ≤ indBool (thresh a y) := by
  simp only [thresh, indBool]
  by_cases hx : 46700000000000000000000 - a ≤ x.val
  · have hy : 46700000000000000000000 - a ≤ y.val := Nat.le_trans hx hxy
    simp [hx, hy]
  · by_cases hy : 46700000000000000000000 - a ≤ y.val <;> simp [hx, hy] <;> grind

theorem thresh_le_mono {a b : Nat} (hab : a ≤ b) (x : Fin 46700000000000000000000) :
    thresh a x = true → thresh b x = true := by
  simp only [thresh, decide_eq_true_eq]; omega

theorem revSeed_invol (x : Fin 46700000000000000000000) : revSeed (revSeed x) = x :=
  Fin.ext (by simp only [revSeed]; omega)

theorem thresh_rev {a : Nat} (ha : a ≤ 46700000000000000000000) (x : Fin 46700000000000000000000) :
    !(thresh a (revSeed x)) = thresh (46700000000000000000000 - a) x := by
  simp only [thresh, revSeed]
  by_cases h : 46700000000000000000000 - (46700000000000000000000 - a) ≤ x.val
  · simp [h, show ¬(46700000000000000000000 - a ≤ 46699999999999999999999 - x.val) by omega]
  · simp [h, show 46700000000000000000000 - a ≤ 46699999999999999999999 - x.val by omega]

/-! ### Part 1: Finite-Prefix Sum Helpers -/

def sumPrefix (f : Nat → Rat) : Nat → Rat
  | 0 => 0
  | k + 1 => sumPrefix f k + f k

theorem sumListRat_append {α : Type} (f : α → Rat) (l1 l2 : List α) :
    sumListRat f (l1 ++ l2) = sumListRat f l1 + sumListRat f l2 := by
  induction l1 with | nil => simp [sumListRat]; grind | cons a as ih => simp only [List.cons_append, sumListRat, ih]; grind
theorem sumFinRat_eq_sumPrefix {n : Nat} (f : Fin n → Rat) :
    sumFinRat f = sumPrefix (fun k => if h : k < n then f ⟨k, h⟩ else 0) n := by
  suffices ∀ m, m ≤ n → sumListRat f ((List.finRange n).take m) =
      sumPrefix (fun k => if h : k < n then f ⟨k, h⟩ else 0) m by
    have h := this n (Nat.le_refl n)
    rwa [List.take_of_length_le (Nat.le_of_eq (@List.length_finRange n))] at h
  intro m hm; induction m with
  | zero => simp [sumListRat, sumPrefix]
  | succ k ih =>
    have htake : (List.finRange n).take (k + 1) = (List.finRange n).take k ++ [⟨k, by omega⟩] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using (show k < n by omega))]; simp [List.getElem_finRange]
    rw [htake, sumListRat_append, ih (by omega), sumPrefix]; simp only [sumListRat, show k < n by omega, ↓reduceDIte]; grind
theorem sumPrefix_congr (f g : Nat → Rat) (n : Nat) (h : ∀ k, k < n → f k = g k) :
    sumPrefix f n = sumPrefix g n := by
  induction n with | zero => rfl | succ k ih => simp only [sumPrefix, ih (fun j hj => h j (by omega)), h k (by omega)]
theorem sumPrefix_add (f g : Nat → Rat) (n : Nat) :
    sumPrefix (fun k => f k + g k) n = sumPrefix f n + sumPrefix g n := by
  induction n with | zero => simp [sumPrefix]; grind | succ k ih => simp only [sumPrefix, ih]; grind
theorem sumPrefix_const (c : Rat) (n : Nat) : sumPrefix (fun _ => c) n = (n : Rat) * c := by
  induction n with | zero => simp [sumPrefix] | succ k ih => simp only [sumPrefix, ih, Rat.natCast_add]; grind

theorem sumPrefix_indicator (n k0 : Nat) (c : Rat) (hk : k0 < n) :
    sumPrefix (fun k => if k = k0 then c else 0) n = c := by
  induction n with
  | zero => omega
  | succ m ih =>
    simp only [sumPrefix]
    by_cases heq : m = k0
    · subst heq; simp only [↓reduceIte]
      have hz : sumPrefix (fun k => if k = m then c else 0) m = 0 := by
        rw [sumPrefix_congr _ (fun _ => 0) m (fun j hj => by simp [show j ≠ m by omega]), sumPrefix_const]; grind
      rw [hz]; grind
    · simp only [heq, ↓reduceIte, ih (by omega)]; grind

theorem sumPrefix_ge (n a : Nat) (ha : a ≤ n) :
    sumPrefix (fun k => if n - a ≤ k then (1 : Rat) else 0) n = (a : Rat) := by
  suffices ∀ m, m ≤ n → sumPrefix (fun k => if n - a ≤ k then (1 : Rat) else 0) m =
      if m ≤ n - a then 0 else ((m - (n - a) : Nat) : Rat) by
    have h := this n (Nat.le_refl n)
    by_cases ha0 : a = 0
    · subst ha0; simp at h ⊢; exact h
    · simp only [show ¬(n ≤ n - a) by omega, ↓reduceIte] at h; rwa [show n - (n - a) = a by omega] at h
  intro m hm; induction m with
  | zero => simp [sumPrefix]
  | succ r ih =>
    simp only [sumPrefix, ih (by omega)]
    by_cases h1 : n - a ≤ r
    · by_cases h3 : r ≤ n - a
      · simp only [h1, show ¬(r + 1 ≤ n - a) by omega, h3, ↓reduceIte, show r + 1 - (n - a) = 1 by omega]; grind
      · simp only [h1, show ¬(r + 1 ≤ n - a) by omega, h3, ↓reduceIte, show r + 1 - (n - a) = (r - (n - a)) + 1 by omega, Rat.natCast_add]; grind
    · simp only [h1, show r + 1 ≤ n - a by omega, show r ≤ n - a by omega, ↓reduceIte]; grind

theorem sumPrefix_rev (f : Nat → Rat) (n : Nat) :
    sumPrefix (fun k => f (n - 1 - k)) n = sumPrefix f n := by
  suffices ∀ m, m ≤ n → sumPrefix (fun k => f (n - 1 - k)) m + sumPrefix f (n - m) = sumPrefix f n by
    have h := this n (Nat.le_refl n); simp only [Nat.sub_self, sumPrefix] at h; grind
  intro m hm; induction m with
  | zero => simp only [sumPrefix, Nat.sub_zero]; grind
  | succ r ih =>
    have h1 := ih (by omega)
    rw [show n - r = (n - (r + 1)) + 1 by omega, sumPrefix] at h1
    simp only [sumPrefix, show n - 1 - r = n - (r + 1) by omega]; grind

/-! ### Part 2: Seed Laws on `Fin 46700000000000000000000` -/

def unifLaw : Fin 46700000000000000000000 → Rat := fun _ => 1 / 46700000000000000000000

def tiltLaw (t : Rat) : Fin 46700000000000000000000 → Rat :=
  fun x => if x.val = 0 then 1 / 46700000000000000000000 - t else if x.val = 46699999999999999999999 then 1 / 46700000000000000000000 + t else 1 / 46700000000000000000000

def pinLaw : Fin 46700000000000000000000 → Rat := fun x => if x.val = 46699999999999999999999 then 1 else 0

def seedLaw {S : Nat} (t : Rat) (pinned : Fin S → Bool) : Fin S → (Fin 46700000000000000000000 → Rat) :=
  fun i => if pinned i then pinLaw else tiltLaw t

theorem unifLaw_isProb : IsProb unifLaw := by
  refine ⟨fun _ => by unfold unifLaw; grind, ?_⟩
  unfold unifLaw; rw [sumFinRat_const]; grind

theorem tiltLaw_isProb {t : Rat} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 46700000000000000000000) : IsProb (tiltLaw t) := by
  refine ⟨fun x => by unfold tiltLaw; split <;> (try split) <;> grind, ?_⟩
  rw [sumFinRat_eq_sumPrefix]
  have hfn : ∀ k, k < 46700000000000000000000 → (if h : k < 46700000000000000000000 then tiltLaw t ⟨k, h⟩ else 0) =
      (1 / 46700000000000000000000 : Rat) + ((if k = 46699999999999999999999 then t else 0) + (if k = 0 then -t else 0)) := fun k hk => by
    simp only [hk, ↓reduceDIte, tiltLaw]
    by_cases h0 : k = 0
    · simp [h0]; grind
    · by_cases h9 : k = 46699999999999999999999 <;> simp [h0, h9] <;> grind
  rw [sumPrefix_congr _ _ 46700000000000000000000 hfn, sumPrefix_add, sumPrefix_add, sumPrefix_const,
      sumPrefix_indicator 46700000000000000000000 46699999999999999999999 t (by omega), sumPrefix_indicator 46700000000000000000000 0 (-t) (by omega)]; grind

theorem tiltLaw_zero : tiltLaw 0 = unifLaw := by
  funext x; unfold tiltLaw unifLaw; split <;> (try split) <;> grind

theorem tiltLaw_lb {t : Rat} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 93400000000000000000000) (x : Fin 46700000000000000000000) :
    1 / 93400000000000000000000 ≤ tiltLaw t x := by
  unfold tiltLaw; split <;> (try split) <;> grind

theorem pinLaw_isProb : IsProb pinLaw := by
  refine ⟨fun x => by unfold pinLaw; split <;> decide, ?_⟩
  rw [sumFinRat_eq_sumPrefix]
  rw [sumPrefix_congr _ (fun k => if k = 46699999999999999999999 then (1 : Rat) else 0) 46700000000000000000000 (fun k hk => by simp [hk, pinLaw])]
  exact sumPrefix_indicator 46700000000000000000000 46699999999999999999999 1 (by omega)

theorem seedLaw_isProb {S : Nat} {t : Rat} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 46700000000000000000000)
    (pinned : Fin S → Bool) (i : Fin S) : IsProb (seedLaw t pinned i) := by
  unfold seedLaw; cases pinned i
  · exact tiltLaw_isProb ht0 ht1
  · exact pinLaw_isProb

theorem unifLaw_thresh {a : Nat} (ha : a ≤ 46700000000000000000000) :
    sumFinRat (fun x : Fin 46700000000000000000000 => unifLaw x * indBool (thresh a x)) = (a : Rat) / 46700000000000000000000 := by
  unfold unifLaw
  rw [sumFinRat_mul_left, sumFinRat_eq_sumPrefix]
  have hcongr : sumPrefix (fun k => if h : k < 46700000000000000000000 then indBool (thresh a ⟨k, h⟩) else 0) 46700000000000000000000 =
      sumPrefix (fun k => if 46700000000000000000000 - a ≤ k then (1 : Rat) else 0) 46700000000000000000000 :=
    sumPrefix_congr _ _ 46700000000000000000000 fun k hk => by
      simp only [hk, ↓reduceDIte, thresh, indBool]
      by_cases h : 46700000000000000000000 - a ≤ k <;> simp [h]
  rw [hcongr, sumPrefix_ge 46700000000000000000000 a ha]; grind

theorem unifLaw_rev (f : Fin 46700000000000000000000 → Rat) :
    sumFinRat (fun x : Fin 46700000000000000000000 => unifLaw x * f (revSeed x)) =
    sumFinRat (fun x : Fin 46700000000000000000000 => unifLaw x * f x) := by
  rw [sumFinRat_eq_sumPrefix, sumFinRat_eq_sumPrefix]
  let g : Nat → Rat := fun k => if h : k < 46700000000000000000000 then unifLaw ⟨k, h⟩ * f ⟨k, h⟩ else 0
  have h1 : sumPrefix (fun k => if h : k < 46700000000000000000000 then unifLaw ⟨k, h⟩ * f (revSeed ⟨k, h⟩) else 0) 46700000000000000000000 =
      sumPrefix (fun k => g (46700000000000000000000 - 1 - k)) 46700000000000000000000 :=
    sumPrefix_congr _ _ 46700000000000000000000 fun k hk => by
      have hk' : 46700000000000000000000 - 1 - k < 46700000000000000000000 := by omega
      simp only [hk, hk', ↓reduceDIte, g, revSeed, unifLaw]
  rw [h1, sumPrefix_rev]

end SplitPriceCoupling
