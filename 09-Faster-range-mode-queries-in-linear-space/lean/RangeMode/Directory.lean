module

public import RangeMode.Product

@[expose] public section

/-! Heavy-key dictionary and deterministic exception lookup. Logical lists
describe dense, random-access arrays. No hash tables or advice. -/
namespace RangeMode

def heavy (A : List Nat) (cap : Nat) : List Nat → List Nat
  | [] => []
  | x::xs =>
    if cap < A.count x ∧ x ∉ xs then x::heavy A cap xs else heavy A cap xs

theorem heavy_spec (A : List Nat) (cap : Nat) (xs : List Nat) :
    (heavy A cap xs).Nodup ∧
      ∀ x, x ∈ heavy A cap xs ↔ x ∈ xs ∧ cap < A.count x := by
  induction xs with
  | nil => simp [heavy]
  | cons x xs ih =>
    rw [heavy]
    split
    · rename_i h
      constructor
      · exact List.nodup_cons.mpr ⟨fun hx => h.2 ((ih.2 x).mp hx).1, ih.1⟩
      intro y
      simp only [List.mem_cons, ih.2]
      by_cases e : y = x
      · subst y; simp [h.1]
      · simp [e]
    · rename_i h
      refine ⟨ih.1, fun y => ?_⟩
      simp only [List.mem_cons, ih.2]
      by_cases e : y = x
      · subst y
        by_cases hs : x ∈ xs
        · simp [hs]
        · have hv : ¬ cap < A.count x := fun hc => h ⟨hc, hs⟩
          simp [hv]
      · simp [e]

def mass (A xs : List Nat) := (xs.map (fun x => A.count x)).sum

theorem mass_cons (A xs : List Nat) (hn : xs.Nodup) (a : Nat) :
    mass (a::A) xs = mass A xs + if a ∈ xs then 1 else 0 := by
  induction xs with
  | nil => simp [mass]
  | cons x xs ih =>
    obtain ⟨hx,hs⟩ := List.nodup_cons.mp hn
    have ht := ih hs
    unfold mass at *
    by_cases he : a = x
    · subst x
      simp [ht,hx]
      omega
    · simp [ht,he,List.count_cons_of_ne he]
      omega

theorem mass_upper (A xs : List Nat) (hn : xs.Nodup) : mass A xs ≤ A.length := by
  induction A with
  | nil =>
    induction xs with
    | nil => simp [mass]
    | cons x xs ih =>
      have ht := ih (List.nodup_cons.mp hn).2
      simp [mass] at *
      exact ht
  | cons a A ih =>
    rw [mass_cons A xs hn, List.length_cons]
    split <;> omega

theorem mass_lower (A xs : List Nat) (cap : Nat)
    (h : ∀ x ∈ xs, cap < A.count x) : xs.length * cap ≤ mass A xs := by
  induction xs with
  | nil => simp [mass]
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    rw [List.length_cons, Nat.succ_mul]
    unfold mass at *
    simp only [List.map_cons, List.sum_cons]
    omega

theorem heavy_size (A : List Nat) (cap : Nat) : (heavy A cap A).length * cap ≤ A.length := by
  obtain ⟨hn,hm⟩ := heavy_spec A cap A
  exact Nat.le_trans (mass_lower A _ cap (fun x hx => ((hm x).mp hx).2)) (mass_upper A _ hn)

def palette (A : List Nat) (g : Nat) : Keys := fun i => ((heavy A (2^g) A)[i]?).getD 0

theorem palette_covers {A : List Nat} {g b : Nat} (h : A.length < 2^b * 2^g) :
    Covers A (palette A g) g b := by
  intro x hx
  have hm := (heavy_spec A (2^g) A).2 x
  have ha : x ∈ A := List.count_pos_iff.mp
    (Nat.lt_of_le_of_lt (Nat.zero_le _) hx)
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp (hm.mpr ⟨ha,hx⟩)
  have hh := heavy_size A (2^g)
  have hl : (heavy A (2^g) A).length < 2^b :=
    Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt hh h)
  refine ⟨i, Nat.lt_trans hi hl, ?_⟩
  simp [palette, List.getElem?_eq_getElem hi, he]

namespace Directory

/-- Precompute one heavy maximizer in linear time in d for an
    exceptional pair. Never used as a query-time scan. -/
def champion (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | d+1 =>
    let old := champion f d
    if f old < f d then d else old

theorem champion_spec {d : Nat} (hd : 0 < d) (f : Nat → Nat) :
    champion f d < d ∧ ∀ i < d, f i ≤ f (champion f d) := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases hz : d = 0
    · subst d
      simp [champion]
    · obtain ⟨hi,hm⟩ := ih (by omega)
      rw [champion]
      dsimp only
      split
      · refine ⟨by omega,fun i h => ?_⟩
        by_cases he : i = d
        · exact Nat.le_of_eq (congrArg f he)
        · have hx := hm i (by omega); omega
      · refine ⟨by omega,fun i h => ?_⟩
        by_cases he : i = d
        · subst i; omega
        · exact hm i (by omega)

def sorted (xs : List Nat) := xs.mergeSort (fun x y => decide (x ≤ y))

theorem sorted_spec (xs : List Nat) : (sorted xs).Pairwise (· ≤ ·) := by
  have trans : ∀ a b c : Nat, decide (a ≤ b) → decide (b ≤ c) → decide (a ≤ c) := by
    simp only [decide_eq_true_eq]
    intro a b c ab bc
    omega
  have total : ∀ a b : Nat, decide (a ≤ b) || decide (b ≤ a) := by
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    intro a b; omega
  simpa [sorted] using List.pairwise_mergeSort (le := fun a b => decide (a ≤ b)) trans total xs

/-- Predicate on prefix lengths. Out of range reads use a bounds check. -/
def test (xs : List Nat) (l j : Nat) : Work Bool :=
  ⟨if j = 0 then false else
    match xs[j-1]? with
    | none => true
    | some x => decide (l ≤ x), 10⟩

def find (xs : List Nat) (l h : Nat) : Work (Option Nat) :=
  let i := Search.boundary (test xs l) h 0
  ⟨if xs[i.val]? = some l then some i.val else none, i.time+10⟩

theorem find_spec {xs : List Nat} {l h : Nat} (hs : xs.Pairwise (· ≤ ·)) (hn : xs.length < 2^h) :
    ((find xs l h).val = none ↔ l ∉ xs) ∧
    (∀ i, (find xs l h).val = some i → xs[i]? = some l) := by
  have htop : (test xs l (0+2^h)).val = true := by
    simp [test, List.getElem?_eq_none (by omega : xs.length ≤ 2^h-1)]
  have hx := Search.boundary_spec (test := test xs l) (lo := 0) (h := h) rfl htop
  let i := (Search.boundary (test xs l) h 0).val
  have hlo : (test xs l i).val = false := hx.2.2.1
  have hhi : (test xs l (i+1)).val = true := hx.2.2.2
  have hm : l ∈ xs → xs[i]? = some l := by
    intro hl
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hl
    have hij : i ≤ j := by
      by_cases he : i ≤ j
      · exact he
      have hb : i ≠ 0 := by omega
      by_cases hg : i-1 < xs.length
      · have hv : xs[j] ≤ xs[i-1] := by
          by_cases eq : i-1 = j
          · simp [eq]
          · exact List.pairwise_iff_getElem.mp hs _ _ hj hg (by omega)
        simp [test,hb,List.getElem?_eq_getElem hg,hv] at hlo
      · simp [test,hb,List.getElem?_eq_none (by omega : xs.length ≤ i-1)] at hlo
    have hi : i < xs.length := by omega
    have hu : xs[j] ≤ xs[i] := by
      simpa [test,List.getElem?_eq_getElem hi] using hhi
    have hd : xs[i] ≤ xs[j] := by
      by_cases ee : i = j
      · simp [ee]
      · exact List.pairwise_iff_getElem.mp hs _ _ hi hj (by omega)
    rw [List.getElem?_eq_getElem hi, Nat.le_antisymm hd hu]
  unfold find
  dsimp
  split
  · rename_i h
    simp [List.mem_of_getElem? h,h]
  · rename_i h
    simp [show l ∉ xs from fun hmem => h (hm hmem)]

theorem find_time (xs : List Nat) (l h : Nat) : (find xs l h).time ≤ h*20+12 := by
  have ht := Search.boundary_time (test := test xs l) (T := 10) (fun _ => Nat.le_refl _) h 0
  dsimp [find]; omega

end Directory
end RangeMode
