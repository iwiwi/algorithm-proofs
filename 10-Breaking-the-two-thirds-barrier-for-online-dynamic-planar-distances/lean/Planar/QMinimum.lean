module
public import Planar.QBisect

@[expose] public section

namespace Planar.QMinimum

abbrev Score := Nat → Nat → Int
abbrev Set := Nat → Prop

def Monge (d : Score) (n m : Nat) :=
  ∀ {i j k l : Nat}, i < j → j < n → k < l → l < m → d i l + d j k ≤ d i k + d j l

def shifted (d : Score) (u v : Nat → Int) : Score := fun i j => d i j + u i + v j
def transpose (d : Score) : Score := fun i j => d j i

def First (d : Score) (i j k : Nat) :=
  d i k < d j k ∨ (d i k = d j k ∧ i ≤ j)

def Win (d : Score) (A : Set) (k i : Nat) := A i ∧ ∀ j, A j → First d i j k

def Min (d : Score) (A : Set) (k : Nat) : Option Nat → Prop
  | none => ∀ i, ¬A i
  | some i => Win d A k i

def union (A B : Set) : Set := fun i => A i ∨ B i
def empty : Set := fun _ => False
def mark (a : Nat) : Set := fun i => i = a

def Earlier (A B : Set) := ∀ i j, A i → B j → i < j
def Small (A : Set) (n : Nat) := ∀ i, A i → i < n

variable {d d' : Score} {n m a i j k l : Nat} {A B : Set}
    {u v : Nat → Int} {x y : Option Nat}

theorem Monge.transpose (h : Monge d n m) : Monge (transpose d) m n := by
  intro i j k l t b s c
  unfold QMinimum.transpose
  have := h s c t b
  omega

theorem Monge.shift (h : Monge d n m) (u v : Nat → Int) : Monge (shifted d u v) n m := by
  intro i j k l t b s c
  have := h t b s c
  unfold shifted
  omega

theorem First.le (h : First d i j k) : d i k ≤ d j k := by unfold First at *;omega

theorem First.join (h : First d i j k) (g : First d j l k) : First d i l k := by
  unfold First at *;omega

theorem First.eq (h : First d i j k) (g : First d j i k) : i = j := by
  unfold First at *;omega

theorem First.of_not (h : ¬First d i j k) : First d j i k := by
  unfold First at *;omega

theorem First.stays (h : First d i j k) (M : Monge d n m)
    (t : i < j) (b : j < n) (s : k < l) (c : l < m) : First d i j l := by
  have := M t b s c
  unfold First at *;omega

theorem Win.unique (h : Win d A k i) (g : Win d A k j) : i = j :=
  (h.2 j g.1).eq (g.2 i h.1)

theorem Win.reverse (h : Win d A k i) (g : Win d A l j) (M : Monge d n m)
    (b : Small A n) (s : k < l) (c : l < m) : j ≤ i := by
  by_cases lt : i < j
  · exact Nat.le_of_eq ((g.2 i h.1).eq ((h.2 _ g.1).stays M lt (b _ g.1) s c))
  · omega

theorem Win.one (d : Score) (a k : Nat) : Win d (mark a) k a :=
  ⟨rfl,fun j (e : j = a) => by subst j; exact .inr ⟨rfl,Nat.le_refl _⟩⟩

theorem Min.unique (h : Min d A k x) (g : Min d A k y) : x = y := by
  cases x <;> cases y
  · rfl
  · exact False.elim (h _ g.1)
  · exact False.elim (g _ h.1)
  · exact congrArg some (Win.unique h g)

theorem Min.get (h : Min d A k x) (ha : A i) : ∃ j, x = some j ∧ Win d A k j := by
  cases x
  · exact False.elim (h _ ha)
  · exact ⟨_,rfl,h⟩

theorem Min.same (h : Min d A k x) (eq : ∀ i, A i ↔ B i)
    (eq' : ∀ i, A i → d i k = d' i k) : Min d' B k x := by
  cases x with
  | none => exact fun i q => h _ ((eq i).mpr q)
  | some i =>
    refine ⟨(eq _).mp h.1,fun j q => ?_⟩
    have q' := (eq _).mpr q
    unfold First
    rw [←eq' _ h.1,←eq' _ q']
    exact h.2 _ q'

theorem Min.offset (h : Min d A k x) (v : Nat → Int) :
    Min (fun i j => v j + d i j) A k x := by
  cases x
  · exact h
  · refine ⟨h.1,fun j q => ?_⟩
    have := h.2 _ q
    unfold First at *
    dsimp only
    omega

def leftWins (d : Score) (k : Nat) : Option Nat → Option Nat → Bool
  | none, _ => false
  | some _, none => true
  | some i, some j => decide (d i k ≤ d j k)

theorem left_true (h : Min d A k x) (g : Min d B k y) (e : Earlier A B)
    (t : leftWins d k x y = true) : Min d (union A B) k x := by
  cases x with
  | none => simp [leftWins] at t
  | some i =>
    refine ⟨.inl h.1,fun j q => ?_⟩
    rcases q with a|a
    · exact h.2 _ a
    obtain ⟨z,rfl,p⟩ := g.get a
    simp only [leftWins,decide_eq_true_eq] at t
    exact First.join (j:=z) (by have := e _ _ h.1 p.1; unfold First;omega) (p.2 _ a)

theorem left_false (h : Min d A k x) (g : Min d B k y)
    (t : leftWins d k x y ≠ true) : Min d (union A B) k y := by
  cases y with
  | none =>
    rintro i (a|a)
    · obtain ⟨z,rfl,_⟩ := h.get a
      exact t rfl
    · exact g _ a
  | some i =>
    refine ⟨.inr g.1,fun j q => ?_⟩
    rcases q with a|a
    · obtain ⟨z,rfl,p⟩ := h.get a
      have t : ¬d z k ≤ d i k := fun u => t (decide_eq_true u)
      exact First.join (j:=z) (.inl (by omega)) (p.2 _ a)
    · exact g.2 _ a

theorem increasing (h : Min d A k x) (g : Min d B k y)
    {x' y' : Option Nat} (h' : Min d A l x') (g' : Min d B l y')
    (M : Monge d n m) (e : Earlier A B) (b : Small B n)
    (s : k < l) (c : l < m)
    (t : leftWins d k x y = true) : leftWins d l x' y' = true := by
  cases x with
  | none => simp [leftWins] at t
  | some i =>
    obtain ⟨z,rfl,p⟩ := h'.get h.1
    cases y' with
    | none => rfl
    | some j =>
      have a := left_true h g e t
      have u := (a.2 j (.inr g'.1)).stays M (e _ _ h.1 g'.1) (b _ g'.1) s c
      exact decide_eq_true ((p.2 _ h.1).join u).le

end Planar.QMinimum
