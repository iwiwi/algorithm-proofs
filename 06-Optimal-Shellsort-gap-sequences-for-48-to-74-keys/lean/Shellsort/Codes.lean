module

public import Shellsort.Pass

/-!
# Binary codes for reduced tables

On k optional gaps starting at h, the bit of greatest weight represents
gap h. Larger gaps are executed earlier, hence are prepended.
-/

@[expose] public section
namespace Shellsort.Codes

def gaps : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | k+1, h, m =>
    if m < 2^k then gaps k (h+1) m
    else gaps k (h+1) (m - 2^k) ++ [h]

theorem gaps_left {k m : Nat} (h : Nat) (hm : m < 2^k) :
    gaps (k+1) h m = gaps k (h+1) m := by
  rw [gaps,ite_eq_left hm]

theorem gaps_right {k m : Nat} (h : Nat) (hm : 2^k ≤ m) :
    gaps (k+1) h m = gaps k (h+1) (m - 2^k) ++ [h] := by
  rw [gaps,ite_eq_right (Nat.not_lt.mpr hm)]

theorem optional {hs : List Nat} {n : Nat} (hsn : Reduced n hs) :
    ∃ ps, hs = ps ++ [1] ∧ ps.Pairwise (· > ·) ∧ (∀ h ∈ ps, 2 ≤ h ∧ h < n) := by
  induction hs generalizing n with
  | nil => contradiction
  | cons h hs ih =>
    cases hs with
    | nil =>
      change h = 1 ∧ _ at hsn
      exact ⟨[],by simp [hsn.1]⟩
    | cons j hs =>
      obtain ⟨hh,hn,hr⟩ := hsn
      obtain ⟨ps,hp,hd,hb⟩ := ih hr
      refine ⟨h::ps,by rw [hp]; rfl, List.pairwise_cons.mpr ⟨fun q hq => (hb q hq).2,hd⟩,?_⟩
      intro q hq
      rcases List.mem_cons.mp hq with rfl|hq
      · exact ⟨hh,hn⟩
      · exact ⟨(hb q hq).1,Nat.lt_trans (hb q hq).2 hn⟩

theorem has_code (k h : Nat) (ps : List Nat) (hd : ps.Pairwise (· > ·))
    (hb : ∀ p ∈ ps, h ≤ p ∧ p < h+k) : ∃ m < 2^k, ps = gaps k h m := by
  induction k generalizing h ps with
  | zero =>
    cases ps with
    | nil => exact ⟨0,by decide,rfl⟩
    | cons p ps => have := hb p (by simp); omega
  | succ k ih =>
    by_cases hp : h ∈ ps
    · obtain ⟨l,r,rfl⟩ := List.append_of_mem hp
      obtain ⟨hl,hr,ha⟩ := List.pairwise_append.mp hd
      have hr0 : r = [] := by
        cases r with
        | nil => rfl
        | cons q r =>
          have hgt := (List.pairwise_cons.mp hr).1 q (by simp)
          have hle := (hb q (by simp)).1
          omega
      subst r
      obtain ⟨m,hm,he⟩ := ih (h+1) l hl (by
        intro q hq
        have := ha q hq h (by simp)
        have := hb q (by simp [hq])
        omega)
      refine ⟨2^k + m,by rw [Nat.pow_succ]; omega,?_⟩
      rw [gaps_right h (by omega),Nat.add_sub_cancel_left,he]
    · obtain ⟨m,hm,he⟩ := ih (h+1) ps hd (by
        intro q hq
        have hne : q ≠ h := fun eq => hp (eq ▸ hq)
        have := hb q hq
        omega)
      exact ⟨m,by rw [Nat.pow_succ]; omega,by rw [gaps_left _ hm,he]⟩

theorem covers {hs : List Nat} (hr : Reduced 48 hs) :
    ∃ m < 2^46, hs = gaps 46 2 m ++ [1] := by
  obtain ⟨ps,rfl,hd,hb⟩ := optional hr
  obtain ⟨m,hm,he⟩ := has_code 46 2 ps hd hb
  exact ⟨m,hm,by rw [he]⟩

/-- Executing a block gives at least b comparisons and leaves a state
that permits all the costs of y on the continuation. -/
def Yields (x y : List Nat) (b : Nat) (hs : List Nat) : Prop :=
  ∀ rest, b + cost y rest ≤ cost x (hs ++ rest)

/-- Value obtained by choosing the high bit a and the lower k bits u. -/
def high (k : Nat) (a : Bool) (u : Nat) := if a then 2^k + u else u

/-- In an open branch the more significant bits are already different.
All choices of remaining gaps leave x unchanged. We must also certify
the bound for choices at least l. In a closed branch the bound is only
needed on [l,r]. -/
structure Bound (k h l r : Nat) (wide : Bool) (x y : List Nat) (b : Nat) : Prop where
  perm : y.Perm x
  quiet : wide = true → y = x ∧ b ≤ k ∧ ∀ m < 2^k, Yields x x 0 (gaps k h m)
  hit : ∀ m < 2^k, l ≤ m → (m ≤ r ∨ wide = true) → Yields x y b (gaps k h m)

theorem base (h : Nat) (x : List Nat) (wide : Bool) : Bound 0 h 0 0 wide x x 0 := by
  constructor
  · exact .rfl
  · exact fun _ => ⟨rfl,Nat.le_refl _,fun _ _ _ => by simp [gaps]⟩
  · exact fun _ _ _ _ _ => by simp [gaps]

/-- In a variable block, paying for a single selected gap of size h
can replace paying for any one larger gap. -/
theorem swing {k h l r b : Nat} {x y : List Nat} {a c wide : Bool}
    (hp : 0 < h) (hn : x.length = h + (k+1))
    (prev : Bound k (h+1) l r true x y b)
    (unchanged : (pass y h).1 = y) (single : a = true → b = 0) :
    Bound (k+1) h (high k a l) (high k c r) wide x y (b + if a then k+1 else 0) := by
  obtain ⟨rfl,hb,hzero⟩ := prev.quiet rfl
  have hmin : k+1 ≤ (pass y h).2 := by
    have := pass_min y hp
    omega
  have hcost (rest : List Nat) :
      cost y (h::rest) = (pass y h).2 + cost y rest := by simp only [cost,unchanged]
  have hquiet (m : Nat) (hm : m < 2^(k+1)) : Yields y y 0 (gaps (k+1) h m) := by
    intro rest
    by_cases hu : m < 2^k
    · rw [gaps_left _ hu]
      exact hzero _ hu rest
    · rw [gaps_right _ (Nat.le_of_not_lt hu),List.append_assoc,List.singleton_append]
      have := hzero (m - 2^k) (by rw [Nat.pow_succ] at hm; omega) (h::rest)
      rw [hcost] at this
      omega
  constructor
  · exact .rfl
  · refine fun _ => ⟨rfl,?_,hquiet⟩
    cases a <;> simp_all <;> omega
  · intro m hm ht _ rest
    by_cases hu : m < 2^k
    · have ha : a = false := by cases a <;> simp [high] at ht ⊢ <;> omega
      rw [gaps_left _ hu,ha]
      simp only [Bool.false_eq_true,↓reduceIte,Nat.add_zero]
      exact prev.hit _ hu (by simpa [high,ha] using ht) (.inr rfl) rest
    · rw [gaps_right _ (Nat.le_of_not_lt hu),List.append_assoc,List.singleton_append]
      have := hzero (m - 2^k) (by rw [Nat.pow_succ] at hm; omega) (h::rest)
      rw [hcost] at this
      cases a <;> simp_all <;> omega

theorem skip {k h l r b : Nat} {x y : List Nat}
    (hr : r < 2^k) (prev : Bound k (h+1) l r false x y b) :
    Bound (k+1) h l r false x y b := by
  refine ⟨prev.perm,by simp,?_⟩
  intro m _ hlo hhi
  have hu : m < 2^k := by simp at hhi; omega
  rw [gaps_left _ hu]
  exact prev.hit _ hu hlo hhi

theorem take {k h l r b : Nat} {x y : List Nat}
    (hp : 0 < h) (prev : Bound k (h+1) l r false x y b) :
    Bound (k+1) h (2^k + l) (2^k + r) false x (pass y h).1 (b + (pass y h).2) := by
  refine ⟨(pass_perm _ hp).trans prev.perm,by simp,?_⟩
  intro m hm hlo hhi rest
  rw [Nat.pow_succ] at hm
  simp at hhi
  rw [gaps_right _ (by omega),List.append_assoc,List.singleton_append,Nat.add_assoc]
  exact prev.hit _ (by omega) (by omega) (.inl (by omega)) (h::rest)

/-- The numerical range used by a consecutive block of certificate rows. -/
def Covered (lo hi : Nat) : Prop :=
  ∀ m, m < 2^46 → lo ≤ m → m < hi →
    ∃ xs, Input 48 xs ∧ 419 ≤ cost xs (gaps 46 2 m ++ [1])

theorem Covered.join {a b c : Nat} (l : Covered a b) (r : Covered b c) :
    Covered a c := by
  intro m hm lo hi
  by_cases t : m < b
  · exact l _ hm lo t
  · exact r _ hm (Nat.le_of_not_lt t) hi

end Shellsort.Codes
