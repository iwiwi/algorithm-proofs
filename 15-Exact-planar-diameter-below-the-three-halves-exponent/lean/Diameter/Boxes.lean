module

public import Diameter.Bisection

@[expose] public section

/-!
# Static range searching

Each nonempty canonical list has a payload, for instance a secondary
index or an upper envelope. Partition by a stored integer coordinate.
Stable filtering preserves the rank order in every canonical list.
Empty branches get a single empty record and no payload.
-/

namespace Diameter.Range

inductive Tree (α : Type) where
  | nil
  | node (v : α) (left right : Tree α)
  deriving Repr

variable {X A B : Type}

def lower (key : X → Nat) (m : Nat) (xs : List X) := xs.filter (fun x => decide (key x < m))
def upper (key : X → Nat) (m : Nat) (xs : List X) := xs.filter (fun x => decide (m ≤ key x))

theorem lengths (key : X → Nat) (m : Nat) (xs : List X) :
    (lower key m xs).length + (upper key m xs).length = xs.length := by
  unfold lower upper
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : key x < m
    · simp [h, Nat.not_le.mpr h]; omega
    · simp [h,Nat.le_of_not_gt h]; omega

theorem lower_sub (key : X → Nat) (m : Nat) (xs : List X) :
    (lower key m xs).Sublist xs := List.filter_sublist

theorem upper_sub (key : X → Nat) (m : Nat) (xs : List X) :
    (upper key m xs).Sublist xs := List.filter_sublist

@[simp] theorem in_lower {key : X → Nat} {m : Nat} {xs : List X} {x : X} :
    x ∈ lower key m xs ↔ x ∈ xs ∧ key x < m := by simp [lower]

@[simp] theorem in_upper {key : X → Nat} {m : Nat} {xs : List X} {x : X} :
    x ∈ upper key m xs ↔ x ∈ xs ∧ m ≤ key x := by simp [upper]

/-- Build for [a,a+2^h). The two filters take two passes over the
current list. Each iteration reads one stored coordinate. -/
def make (key : X → Nat) (pack : List X → Meter A) (a : Nat) :
    Nat → List X → Meter (Tree A)
  | _, [] => ⟨.nil,1⟩
  | 0, x::xs =>
    let b := pack (x::xs)
    ⟨.node b.out .nil .nil, b.work+1⟩
  | h+1, x::xs =>
    let m := a + 2^h
    let l := make key pack a h (lower key m (x::xs))
    let r := make key pack m h (upper key m (x::xs))
    let b := pack (x::xs)
    ⟨.node b.out l.out r.out,b.work+l.work+r.work+2*(x::xs).length+1⟩

/-- A bound on the payload work per row, including fixed costs. -/
def Linear (pack : List X → Meter A) (xs : List X) (c : Nat) :=
  ∀ ys, ys.Sublist xs → ys ≠ [] → (pack ys).work ≤ c * ys.length

theorem Linear.sub {pack : List X → Meter A} {xs ys : List X} {c : Nat}
    (p : Linear pack xs c) (s : ys.Sublist xs) : Linear pack ys c :=
  fun zs h => p zs (h.trans s)

theorem make_work {key : X → Nat} {pack : List X → Meter A}
    {xs : List X} {c : Nat} (h a : Nat) (p : Linear pack xs c) :
    (make key pack a h xs).work ≤ 1 + (c+4)*(h+1)*xs.length := by
  induction h generalizing a xs with
  | zero =>
    cases xs with
    | nil => simp [make]
    | cons x xs =>
      have := p (x::xs) (.refl _) (by simp)
      simp only [make,Nat.zero_add,Nat.mul_one]
      rw [Nat.add_mul]
      omega
  | succ h ih =>
    cases xs with
    | nil => simp [make]
    | cons x xs =>
      let m := a+2^h
      have b := p (x::xs) (.refl _) (by simp)
      have l := ih a (p.sub (lower_sub key m _))
      have r := ih m (p.sub (upper_sub key m _))
      have t := Nat.add_le_add l r
      rw [Nat.add_add_add_comm, ←Nat.mul_add,lengths] at t
      rw [make]
      dsimp only
      rw [Nat.mul_succ (c+4) (h+1),Nat.add_mul ((c+4)*(h+1)), Nat.add_mul c 4 (x::xs).length]
      have pos : 1 ≤ (x::xs).length := by simp
      unfold m at t
      omega

/-- The indices are stored on [a,a+s), and f is the payload query.
Both recursive calls are charged at every partial overlap. -/
def search (f : A → Meter Bool) (l u a s : Nat) : Tree A → Meter Bool
  | .nil => ⟨false,1⟩
  | .node b left right =>
    if u ≤ l ∨ u ≤ a ∨ a+s ≤ l then ⟨false,1⟩
    else if l ≤ a ∧ a+s ≤ u then (f b).add 1
    else
      let x := search f l u a (s/2) left
      let y := search f l u (a+s/2) (s/2) right
      ⟨x.out || y.out,x.work+y.work+1⟩

def interior (a s i : Nat) := if a < i ∧ i < a+s then 1 else 0

def cuts (l u a s : Nat) := interior a s l + interior a s u

theorem interior_split (a s i : Nat) :
    interior a s i + interior (a+s) s i ≤ interior a (s*2) i := by
  unfold interior
  split <;> split <;> split <;> omega

theorem cuts_split (l u a s : Nat) :
    cuts l u a s + cuts l u (a+s) s ≤ cuts l u a (s*2) := by
  have := interior_split a s l
  have := interior_split a s u
  unfold cuts
  omega

theorem cuts_le (l u a s : Nat) : cuts l u a s ≤ 2 := by
  unfold cuts interior
  split <;> split <;> omega

theorem cuts_pos {l u a s : Nat} (nd : ¬ (u ≤ l ∨ u ≤ a ∨ a+s ≤ l))
    (nf : ¬ (l ≤ a ∧ a+s ≤ u)) : 1 ≤ cuts l u a s := by
  unfold cuts interior
  split <;> split <;> omega

def cost (d h c : Nat) := d+1+(d+2)*h*c

theorem cost_split {l u a s : Nat} (d h : Nat) (p : 1 ≤ cuts l u a (s*2)) :
    cost d h (cuts l u a s) + cost d h (cuts l u (a+s) s) + 1 ≤
      cost d (h+1) (cuts l u a (s*2)) := by
  have t := Nat.mul_le_mul_left ((d+2)*h) (cuts_split l u a s)
  rw [Nat.mul_add] at t
  have e := Nat.mul_le_mul_left (d+2) p
  rw [Nat.mul_one] at e
  unfold cost
  rw [Nat.mul_succ (d+2) h,Nat.add_mul ((d+2)*h)]
  omega

def Uniform (pack : List X → Meter A) (xs : List X) (f : A → Meter Bool) (d : Nat) :=
  ∀ ys, ys.Sublist xs → ys ≠ [] → (f (pack ys).out).work ≤ d

theorem Uniform.sub {pack : List X → Meter A} {xs ys : List X} {f : A → Meter Bool}
    {d : Nat} (p : Uniform pack xs f d) (s : ys.Sublist xs) : Uniform pack ys f d :=
  fun zs h => p zs (h.trans s)

theorem search_work {key : X → Nat} {pack : List X → Meter A}
    {xs : List X} {f : A → Meter Bool} {d : Nat}
    (l u a h : Nat) (p : Uniform pack xs f d) :
    (search f l u a (2^h) (make key pack a h xs).out).work ≤ cost d h (cuts l u a (2^h)) := by
  induction h generalizing a xs with
  | zero =>
    cases xs with
    | nil => simp [make,search,cost] <;> omega
    | cons x xs =>
      have rate := p (x::xs) (.refl _) (by simp)
      simp only [make,search,Nat.pow_zero,cost,Nat.mul_zero,Nat.zero_mul,Nat.add_zero]
      split
      · simp
      split
      · rw [Meter.add_work]; omega
      omega
  | succ h ih =>
    cases xs with
    | nil => simp [make,search,cost] <;> omega
    | cons x xs =>
      have rate := p (x::xs) (.refl _) (by simp)
      simp only [make,search,Nat.pow_succ,Nat.mul_div_cancel _ (by decide : 0 < 2)]
      split
      · dsimp only; unfold cost; omega
      next nd =>
        split
        · rw [Meter.add_work]; unfold cost; omega
        next nf =>
          exact Nat.le_trans (Nat.succ_le_succ (Nat.add_le_add
              (ih a (p.sub (lower_sub key (a+2^h) _)))
              (ih (a+2^h) (p.sub (upper_sub key (a+2^h) _)))))
            (cost_split d h (cuts_pos nd nf))

end Diameter.Range
