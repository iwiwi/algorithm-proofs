module
public import Reach.Segments

@[expose] public section

/-! Cutting a positive block range into at most three signed subranges.
The rank function maps block indices back to the destination list. -/
namespace Reach.Bands
open Publish

def Ordered (f : Nat → Nat) (n : Nat) :=
  ∀ i j, i ≤ j → j < n → f i ≤ f j

def lower (f : Nat → Nat) (t : Nat) : Nat → Nat → Nat → Nat
  | 0,l,_ => l
  | k+1,l,r =>
    if r ≤ l then l else
    let m := (l+r)/2
    if f m < t then lower f t k (m+1) r else lower f t k l m

variable {l r n h : Nat} {f : Nat → Nat}

theorem boundary (ord : Ordered f n) (t : Nat)
    (lr : l ≤ r) (size : r ≤ n) (width : r < l+2^h) :
    let j := lower f t h l r
    l ≤ j ∧ j ≤ r ∧ ∀ i, l ≤ i → i < r → (f i < t ↔ i < j) := by
  induction h generalizing l r with
  | zero =>
    simp only [Nat.pow_zero] at width
    dsimp only [lower]
    exact ⟨Nat.le_refl _,lr,fun i a b => False.elim (by omega)⟩
  | succ k ih =>
    rw [Nat.pow_succ] at width
    simp only [lower]
    split
    · exact ⟨Nat.le_refl _,lr,fun i a b => False.elim (by omega)⟩
    · let m := (l+r)/2
      have lm : l ≤ m := by unfold m; omega
      have mr : m < r := by unfold m; omega
      split
      · rename_i hit
        have fm : f m < t := hit
        obtain ⟨a,b,c⟩ := ih (l := m+1) (r := r) (by omega) size (by unfold m; omega)
        refine ⟨Nat.le_trans (Nat.le_trans lm (Nat.le_succ _)) a,b,?_⟩
        intro i il ir
        by_cases small : i ≤ m
        · have lt := Nat.lt_of_le_of_lt (ord _ _ small (by omega)) fm
          exact iff_of_true lt (Nat.lt_of_lt_of_le (by omega) a)
        · exact c _ (by omega) ir
      · rename_i miss
        have fm : t ≤ f m := Nat.le_of_not_gt miss
        obtain ⟨a,b,c⟩ := ih (l := l) (r := m) lm (by omega) (by unfold m; omega)
        refine ⟨a,Nat.le_trans b (Nat.le_of_lt mr),?_⟩
        intro i il ir
        by_cases small : i < m
        · exact c _ il small
        · have hi := Nat.le_trans fm (ord m i (by omega) (by omega))
          exact iff_of_false (by omega) (Nat.not_lt.mpr (Nat.le_trans b (by omega)))

def spanBounds : Range → Nat × Nat
  | none => (0,0)
  | some (a,b) => (a,max a (b+1))

theorem span_ok (e : Range) (i : Nat) :
    (spanBounds e).1 ≤ (spanBounds e).2 ∧
    (contains e i = true ↔ (spanBounds e).1 ≤ i ∧ i < (spanBounds e).2) := by
  cases e with
  | none => simp [spanBounds,contains]
  | some p => simp [spanBounds,contains]; omega

abbrev Chunk := Nat × Nat × Bool

def partition (l r a b : Nat) (c : Bool) : List Chunk :=
  [(l,a,!c),(a,b,c),(b,r,!c)]

def emits (s : List Chunk) (i : Nat) (c : Bool) :=
  ∃ a b, (a,b,c) ∈ s ∧ a ≤ i ∧ i < b

theorem by_parts {a b : Nat} (start : l ≤ a) (mid : a ≤ b) (stop : b ≤ r)
    (bit c : Bool) (i : Nat) :
    emits (partition l r a b bit) i c ↔
      l ≤ i ∧ i < r ∧ c = (if a ≤ i ∧ i < b then bit else !bit) := by
  simp only [emits,partition,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
  constructor
  · rintro ⟨u,v,(⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩),t,k⟩ <;>
      split <;> simp <;> omega
  · rintro ⟨u,v,rfl⟩
    by_cases j : i < a
    · exact ⟨l,a,.inl ⟨rfl,rfl,ite_eq_right (by omega)⟩,u,j⟩
    by_cases k : i < b
    · exact ⟨a,b,.inr (.inl ⟨rfl,rfl,ite_eq_left (by omega)⟩),by omega,k⟩
    · exact ⟨b,r,.inr (.inr ⟨rfl,rfl,ite_eq_right (by omega)⟩),by omega,v⟩

def spanSign (a b : Range) := if touches a b then b else a

def cut (f : Nat → Nat) (h l r : Nat) (a b : Range) :=
  let e := spanBounds (spanSign a b)
  partition l r (lower f e.1 h l r) (lower f e.2 h l r) (touches a b)

theorem interval_sign (a b : Range) (i : Nat) :
    choose a b i =
      if contains (spanSign a b) i then touches a b else !touches a b := by
  unfold choose spanSign
  cases touches a b <;> simp

theorem cut_correct (ord : Ordered f n) (lr : l ≤ r) (size : r ≤ n)
    (width : r < l+2^h) (a b : Range) (i : Nat) (c : Bool) :
    emits (cut f h l r a b) i c ↔
      l ≤ i ∧ i < r ∧ c = choose a b (f i) := by
  let e := spanSign a b
  let start := (spanBounds e).1
  let stop := (spanBounds e).2
  have ordered : start ≤ stop := (span_ok e 0).1
  obtain ⟨x,y,u⟩ := boundary ord start lr size width
  obtain ⟨z,w,v⟩ := boundary ord stop lr size width
  have mid : lower f start h l r ≤ lower f stop h l r := by
    by_cases k : lower f stop h l r < r
    · have ha := u _ z k
      have hb := v _ z k
      omega
    · omega
  unfold cut
  rw [by_parts x mid w,interval_sign]
  apply and_congr_right
  intro lo
  apply and_congr_right
  intro hi
  have low := u i lo hi
  have high := v i lo hi
  have eq : contains e (f i) = true ↔ lower f start h l r ≤ i ∧ i < lower f stop h l r := by
    rw [(span_ok e (f i)).2]
    exact and_congr (by change start ≤ _ ↔ _; omega) high
  simp only [← eq,e]

theorem cut_size (f : Nat → Nat) (h l r : Nat) (a b : Range) :
    (cut f h l r a b).length = 3 := rfl

end Reach.Bands
