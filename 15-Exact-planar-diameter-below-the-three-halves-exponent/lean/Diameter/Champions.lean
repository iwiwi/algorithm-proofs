module

public import Diameter.Crossing
public import Diameter.Bisection

@[expose] public section

/-!
# Merging ordered rows

The two sons of a balanced row tree have a single switch. Ties of whole
suffixes go to the right. At a query interval lying on one side of this
switch, one single row of that son dominates every row of the other son
throughout the interval. This permits minimization over the interval before
maximization over its rows.
-/

namespace Diameter.Envelope

variable {X : Type} {f : X → Nat → Int} {n i j k : Nat} {x y z : X}

/-- After the earlier row strictly loses it can never strictly win again. -/
def Step (f : X → Nat → Int) (n : Nat) (x y : X) :=
  ∀ j k, j < k → k < n → f x j < f y j → f x k ≤ f y k

/-- Weak lexicographic comparison on the suffix [i,n). -/
def Lex (f : X → Nat → Int) (n i : Nat) (x y : X) :=
  ∀ j, i ≤ j → j < n →
    (∀ k, i ≤ k → k < j → f x k = f y k) → f x j ≤ f y j

theorem Lex.self (f : X → Nat → Int) (n i : Nat) (x : X) : Lex f n i x x :=
  fun _ _ _ _ => Int.le_refl _

theorem Lex.now (a : Lex f n i x y) (inside : i < n) : f x i ≤ f y i :=
  a i (Nat.le_refl _) inside (fun _ _ _ => by omega)

theorem Lex.trans (a : Lex f n i x y) (b : Lex f n i y z) : Lex f n i x z := by
  intro j ij jn eq
  have prior (k : Nat) (ik : i ≤ k) (kj : k < j) :
      f x k = f y k ∧ f y k = f z k := by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      have p := a k ik (by omega) (fun r ir rk => (ih r rk ir (by omega)).1)
      have q := b k ik (by omega) (fun r ir rk => (ih r rk ir (by omega)).2)
      have := eq k ik kj
      omega
  exact Int.le_trans (a j ij jn (fun r p q => (prior r p q).1))
    (b j ij jn (fun r p q => (prior r p q).2))

theorem Lex.total (f : X → Nat → Int) (n i : Nat) (x y : X) :
    Lex f n i x y ∨ Lex f n i y x := by
  by_cases h : Lex f n i x y
  · exact .inl h
  right
  intro j ij jn eq
  apply Classical.byContradiction
  intro bad
  apply h
  intro k ik kn same
  rcases Nat.lt_trichotomy k j with a | a | a
  · exact Int.le_of_eq (eq _ ik a).symm
  · subst k; omega
  · have := same j ij a; omega

theorem Step.lex (s : Step f n x y) :
    Lex f n i x y ↔ ∀ j, i ≤ j → j < n → f x j ≤ f y j := by
  refine ⟨?_, fun h j ij jn _ => h j ij jn⟩
  intro h j ij jn
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases strict : f y j < f x j
    · apply h j ij jn
      intro k ik kj
      have := ih k kj ik (by omega)
      have := s k j kj jn
      omega
    · omega

theorem Step.left (s : Step f n x y) (lose : ¬Lex f n i x y)
    (ji : j ≤ i) (_jn : j < n) : f y j ≤ f x j := by
  by_cases h : f x j < f y j
  · apply False.elim
    apply lose
    apply s.lex.mpr
    intro k ik kn
    rcases Nat.eq_or_lt_of_le (Nat.le_trans ji ik) with eq | lt
    · subst k; omega
    exact s j k lt kn h
  omega

/-- A weak champion is enough because an equality between sons always
takes the right son in the merge. -/
def Best (f : X → Nat → Int) (n i : Nat) (xs : List X) (x : X) :=
  x ∈ xs ∧ ∀ a ∈ xs, Lex f n i a x

variable {xs ys : List X}

theorem Best.single (f : X → Nat → Int) (n i : Nat) (x : X) : Best f n i [x] x :=
  ⟨by simp,fun a h => by obtain rfl := List.mem_singleton.mp h; exact Lex.self _ _ _ _⟩

theorem Best.right (a : Best f n i xs x) (b : Best f n i ys y)
    (h : Lex f n i x y) : Best f n i (xs++ys) y := by
  refine ⟨List.mem_append_right _ b.1,?_⟩
  intro z mem
  rcases List.mem_append.mp mem with m | m
  · exact (a.2 z m).trans h
  exact b.2 z m

theorem Best.left (a : Best f n i xs x) (b : Best f n i ys y)
    (h : ¬Lex f n i x y) : Best f n i (xs++ys) x := by
  refine ⟨List.mem_append_left _ a.1,?_⟩
  intro z mem
  rcases List.mem_append.mp mem with m | m
  · exact a.2 z m
  exact (b.2 z m).trans ((Lex.total ..).resolve_left h)

/-- The earlier son wins strictly against the entire later son. -/
def LeftAt (f : X → Nat → Int) (n : Nat) (xs ys : List X) (i : Nat) :=
  ∃ x ∈ xs, ∀ y ∈ ys, ¬Lex f n i x y

theorem leftAt_iff (a : Best f n i xs x) (b : Best f n i ys y) :
    LeftAt f n xs ys i ↔ ¬Lex f n i x y := by
  constructor
  · rintro ⟨z,m,c⟩ h
    exact c y b.1 ((a.2 _ m).trans h)
  · intro h
    exact ⟨x,a.1,fun z m l => h (l.trans (b.2 _ m))⟩

def Separated (f : X → Nat → Int) (n : Nat) (xs ys : List X) :=
  ∀ x ∈ xs, ∀ y ∈ ys, Step f n x y

theorem LeftAt.earlier (h : LeftAt f n xs ys i) (s : Separated f n xs ys) (ji : j ≤ i) :
    LeftAt f n xs ys j := by
  obtain ⟨x,m,p⟩ := h
  refine ⟨x,m,?_⟩
  intro y b e
  have cmp := s x m y b
  exact p y b (cmp.lex.mpr fun k ik kn => cmp.lex.mp e k (by omega) kn)

theorem LeftAt.dominates (h : LeftAt f n xs ys i) (s : Separated f n xs ys) :
    ∃ x ∈ xs, ∀ y ∈ ys, ∀ j, j ≤ i → j < n → f y j ≤ f x j := by
  obtain ⟨x,m,p⟩ := h
  exact ⟨x,m,fun y b _ => (s x m y b).left (p y b)⟩

theorem right_dominates (h : ¬ LeftAt f n xs ys i) (s : Separated f n xs ys)
    (b : Best f n i ys y) :
    ∀ x ∈ xs, ∀ j, i ≤ j → j < n → f x j ≤ f y j := by
  intro x m
  apply (s x m y b.1).lex.mp
  apply Classical.byContradiction
  intro neg
  exact h ⟨x,m,fun z zmem h => neg (h.trans (b.2 _ zmem))⟩

/-- All columns below r use the left son, all remaining ones the right. -/
def Cut (f : X → Nat → Int) (n : Nat) (xs ys : List X) (r : Nat) :=
  r ≤ n ∧ ∀ i, i < n → (i < r ↔ LeftAt f n xs ys i)

theorem cut_search {p : Nat → Meter Bool} {fee : Nat} (s : Separated f n xs ys)
    (probe : ∀ i, i < n → ((p i).out = true ↔ LeftAt f n xs ys i) ∧ (p i).work ≤ fee) :
    Cut f n xs ys (bisect p 0 n).out ∧
      (bisect p 0 n).work ≤ 1 + (fee+1)*depth n := by
  let r := lastPass (fun j => (p j).out) n
  have le : r ≤ n := lastPass_le _ _
  have eq (i) (h : i < n) : i < r ↔ LeftAt f n xs ys i := by
    constructor
    · intro ir
      generalize he : r = v at *
      cases v with
      | zero => omega
      | succ j =>
        have hj : (p j).out = true := lastPass_pass he
        exact ((probe _ (by omega)).1.mp hj).earlier s (by omega)
    · intro good
      exact lastPass_greatest h ((probe i h).1.mpr good)
  obtain ⟨out,time⟩ := bisect_spec (p:=p) (fee:=fee) (depth_lt n) (Nat.zero_le r) (by omega)
    (fun i _ inside => ⟨(probe i (by omega)).1.trans (eq i (by omega)).symm,
      (probe i (by omega)).2⟩)
  exact ⟨out.symm ▸ (show Cut f n xs ys r from ⟨le,eq⟩),time⟩

end Diameter.Envelope
