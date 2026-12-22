module

public import RangeMode.Bucket

@[expose] public section

/-! Reduction to entry queries in ordinary integer products. Both input
matrices are indexed with the outer dimension first. -/
namespace RangeMode

abbrev VectorI := Nat → Int
abbrev Matrix := Nat → VectorI

def sumI : Nat → VectorI → Int
  | 0, _ => 0
  | n+1, f => sumI n f + f n

def dot (n : Nat) (u v : VectorI) := sumI n fun i => u i * v i

def entry (dim : Nat) (X Y : Matrix) (i j : Nat) := dot dim (X i) (Y j)

theorem sumI_congr {n : Nat} {x y : VectorI} (h : ∀ i < n, x i = y i) :
    sumI n x = sumI n y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumI, sumI, ih (fun i hi => h i (by omega)), h n (by omega)]

theorem sumI_positive {n : Nat} {f : VectorI} (h : ∀ z < n, 0 ≤ f z) :
    0 ≤ sumI n f ∧ (0 < sumI n f ↔ ∃ z < n, 0 < f z) := by
  induction n with
  | zero => simp [sumI]
  | succ n ih =>
    obtain ⟨hn,he⟩ := ih (fun i hi => h i (by omega))
    have ht := h n (by omega)
    rw [sumI]
    refine ⟨by omega, ?_⟩
    constructor
    · intro hp
      by_cases hz : 0 < f n
      · exact ⟨n,by omega,hz⟩
      obtain ⟨z,hz',hv⟩ := he.mp (by omega)
      exact ⟨z,by omega,hv⟩
    · rintro ⟨z,hz,hv⟩
      by_cases heq : z = n
      · subst z; omega
      have hp := he.mpr ⟨z,by omega,hv⟩
      omega

/-- Finite concatenation, used also for fixed-stride directory slots. -/
def concatRows {α : Type} (n : Nat) (f : Nat → List α) :=
  (List.range n).flatMap f

theorem mem_concat {α : Type} {a : α} {n : Nat} {f : Nat → List α} :
    a ∈ concatRows n f ↔ ∃ i < n, a ∈ f i := by simp [concatRows]

theorem len_concat {α : Type} {n m : Nat} {f : Nat → List α}
    (h : ∀ i, (f i).length = m) :
    (concatRows n f).length = n*m := by
  simp only [concatRows, List.length_flatMap, h, List.map_const',
    List.sum_replicate_nat, List.length_range]

namespace Bucket

/-- A column bucket in the Y-side matrix counts only full buckets. -/
def label (P : Prefixes) (N W p a c i : Nat) := leftBin N W (lhs P p c a) i
def limit (P : Prefixes) (N W p a c j : Nat) :=
  rightBins N W (lhs P p c a) (diff P p c j)

def badRow (P : Prefixes) (N W d rounds j : Nat) : List Nat :=
  concatRows d (fun p => concatRows rounds (fun h => concatRows d (fun c =>
    (List.range W).map (errorSlot N W (lhs P p c (2^h)) (diff P p c j)))))

theorem badRow_size (P : Prefixes) (N W d rounds j : Nat) :
    (badRow P N W d rounds j).length = d * (rounds * (d * W)) := by
  apply len_concat; intro
  apply len_concat; intro
  apply len_concat; intro
  simp

theorem good_compare {A : List Nat} {keys : Keys} {N W d rounds l r p c h : Nat}
    (hw : 0 < W) (hl : l < N) (hlr : l ≤ r)
    (good : l ∉ badRow (prefixCount A keys) N W d rounds r)
    (hp : p < d) (hc : c < d) (hh : h < rounds) :
    let P := prefixCount A keys
    label P N W p (2^h) c l < limit P N W p (2^h) c r ↔
      score P l r p + 2^h ≤ score P l r c := by
  let P := prefixCount A keys
  have hshift := shift_spec (A := A) hlr keys p c (2^h)
  dsimp only at hshift ⊢
  rw [← hshift]
  rcases compare_or_slot (x := lhs P p c (2^h)) hw hl (diff P p c r) with he | ⟨s,hs,he⟩
  · exact he
  · apply False.elim
    apply good
    exact mem_concat.mpr ⟨p,hp,mem_concat.mpr ⟨h,hh,mem_concat.mpr ⟨c,hc,
      List.mem_map.mpr ⟨s,List.mem_range.mpr hs,he⟩⟩⟩⟩

/-- Coordinate z = B*c+u. A single 1 in each challenger block
    on the left, a prefix of ones on the right. -/
def X (P : Prefixes) (N W B p a : Nat) : Matrix := fun i z =>
  if z % B = label P N W p a (z / B) i then 1 else 0

def Y (P : Prefixes) (N W B p a e : Nat) : Matrix := fun j z =>
  if z / B < e ∧ z % B < limit P N W p a (z / B) j then 1 else 0

theorem product_positive {P : Prefixes} {N W B p a e l r d : Nat}
    (hw : 0 < W) (hb : 0 < B) (hn : N ≤ B*W) (hl : l < N) (he : e ≤ d) :
    0 < entry (d*B) (X P N W B p a) (Y P N W B p a e) l r ↔
    ∃ c < e, label P N W p a c l < limit P N W p a c r := by
  let f := fun z => X P N W B p a l z * Y P N W B p a e r z
  have hf : ∀ z < d*B, 0 ≤ f z := by
    intro z _
    dsimp [f,X,Y]
    split <;> split <;> decide
  rw [show entry (d*B) (X P N W B p a) (Y P N W B p a e) l r = sumI (d*B) f from rfl,
      (sumI_positive hf).2]
  constructor
  · rintro ⟨z, _, hz⟩
    dsimp [f, X, Y] at hz
    split at hz
    · rename_i hzeq
      split at hz
      · rename_i ht
        exact ⟨z/B,ht.1,by rw [← hzeq]; exact ht.2⟩
      · contradiction
    · simp at hz
  · rintro ⟨c,hc,hgood⟩
    let u := label P N W p a c l
    have hu : u < B := leftBin_lt _ hw hn hl
    have hq : (B*c+u) / B = c := by rw [Nat.mul_add_div hb, Nat.div_eq_of_lt hu, Nat.add_zero]
    have hm : (B*c+u) % B = u := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hu]
    refine ⟨B*c+u, (Nat.div_lt_iff_lt_mul hb).mp (by rw [hq]; omega), ?_⟩
    simp [f,X,Y,hm,hq,hc,u,hgood]

/-- Accessor for a grid of (pivot, gap, challenger prefix) products at
    the current endpoints. The next layer implements this accessor. -/
abbrev Products := Nat → Nat → Nat → Work Int

def Realizes (q : Products) (P : Prefixes) (N W B d rounds l r : Nat) : Prop :=
  ∀ p < d, ∀ h < rounds, ∀ e ≤ d,
    (q p (2^h) e).val = entry (d*B) (X P N W B p (2^h)) (Y P N W B p (2^h) e) l r

def tests (q : Products) : Search.Tests := fun p a e =>
  let z := q p a e
  ⟨decide (0 < z.val), z.time + 8⟩

theorem tests_spec {A : List Nat} {keys : Keys} {N W B b rounds l r : Nat}
    {q : Products} (hw : 0 < W) (hb : 0 < B) (hn : N ≤ B*W) (hl : l < N) (hlr : l ≤ r)
    (good : l ∉ badRow (prefixCount A keys) N W (2^b) rounds r)
    (hq : Realizes q (prefixCount A keys) N W B (2^b) rounds l r) :
    Search.TestSpec (tests q) (score (prefixCount A keys) l r) b rounds := by
  intro p hp h hh e he
  dsimp only [tests]
  rw [decide_eq_true_eq, hq p hp h hh e he, product_positive hw hb hn hl he]
  constructor
  · rintro ⟨c,hc,hg⟩
    exact ⟨c,hc,(good_compare hw hl hlr good hp (by omega : c < 2^b) hh).mp hg⟩
  · rintro ⟨c,hc,hg⟩
    exact ⟨c,hc,(good_compare hw hl hlr good hp (by omega : c < 2^b) hh).mpr hg⟩

theorem tests_time {q : Products} {T : Nat}
    (ht : ∀ p a e, (q p a e).time ≤ T) (p a e : Nat) :
    (tests q p a e).time ≤ T + 8 :=
  Nat.add_le_add_right (ht p a e) _

end Bucket
end RangeMode
