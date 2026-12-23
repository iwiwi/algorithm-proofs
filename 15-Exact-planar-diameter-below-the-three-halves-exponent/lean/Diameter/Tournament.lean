module

public import Diameter.Trie

@[expose] public section

/-!
# A priority queue with replacement by handle

A handle addresses a leaf of a sparse persistent binary tournament.
Each occupied leaf offers one pair, ordered by cost and then vertex
number. A replacement writes a single path, with no stale elements.
-/

namespace Diameter

structure Bid where
  cost : Int
  dst : Nat
  deriving BEq, DecidableEq, Inhabited, Repr

namespace Bid

def le (a b : Bid) := a.cost < b.cost ∨ (a.cost = b.cost ∧ a.dst ≤ b.dst)

instance : LE Bid := ⟨le⟩

instance (a b : Bid) : Decidable (a ≤ b) :=
  inferInstanceAs (Decidable (a.cost < b.cost ∨ (a.cost = b.cost ∧ a.dst ≤ b.dst)))

theorem refl (a : Bid) : a ≤ a := .inr ⟨rfl,Nat.le_refl _⟩

theorem order (a b : Bid) : a ≤ b ∨ b ≤ a := by
  change le a b ∨ le b a
  unfold le
  omega

theorem trans {a b c : Bid} (ab : a ≤ b) (bc : b ≤ c) : a ≤ c := by
  change le a b at ab
  change le b c at bc
  change le a c
  unfold le at *
  omega

theorem cost_le {a b : Bid} (ab : a ≤ b) : a.cost ≤ b.cost := by
  change le a b at ab
  unfold le at ab
  omega

def shift (t : Int) (a : Bid) := {a with cost := t+a.cost}

theorem shift_le {a b : Bid} (t : Int) (h : a ≤ b) : shift t a ≤ shift t b := by
  change le a b at h
  change le _ _
  unfold shift le at *
  dsimp only
  omega

def combine : Option Bid → Option Bid → Option Bid
  | none,r => r
  | l,none => l
  | some a,some b => if a ≤ b then some a else some b

/-- The minimum of a possibly empty family of candidates. -/
structure Best (p : Bid → Prop) (a : Option Bid) : Prop where
  real : ∀ x, a = some x → p x
  low : ∀ x, p x → ∃ y, a = some y ∧ y ≤ x

variable {p q r : Bid → Prop} {a b : Option Bid}

theorem absent : Best (fun _ => False) none := ⟨by simp,by simp⟩

theorem exact (a : Option Bid) : Best (fun x => a = some x) a :=
  ⟨fun _ e => e,fun x e => ⟨x,e,refl x⟩⟩

theorem Best.change (m : Best p a) (equal : ∀ x, p x ↔ q x) : Best q a :=
  ⟨fun x e => (equal x).mp (m.real x e),fun x h => m.low x ((equal x).mpr h)⟩

theorem Best.merge (l : Best p a) (r : Best q b) :
    Best (fun x => p x ∨ q x) (combine a b) := by
  cases a with
  | none =>
    have no : ∀ x, ¬ p x := by intro x h; obtain ⟨_,e,_⟩ := l.low _ h; contradiction
    exact r.change (by simp [no])
  | some x =>
    have lt (u) (h : p u) : x ≤ u := by
      obtain ⟨z,e,t⟩ := l.low _ h
      cases e; exact t
    cases b with
    | none =>
      have no : ∀ x, ¬ q x := by intro x h; obtain ⟨_,e,_⟩ := r.low _ h; contradiction
      exact l.change (by simp [no])
    | some y =>
      have rt (u) (h : q u) : y ≤ u := by
        obtain ⟨z,e,t⟩ := r.low _ h
        cases e; exact t
      rw [combine]
      split
      next le =>
        refine ⟨fun z e => .inl (l.real _ e),fun z h => ⟨x,rfl,?_⟩⟩
        exact h.elim (lt z) (fun s => trans le (rt z s))
      next ne =>
        have le := (order x y).resolve_left ne
        refine ⟨fun z e => .inr (r.real _ e),fun z h => ⟨y,rfl,?_⟩⟩
        exact h.elim (fun s => trans le (lt z s)) (rt z)

end Bid

inductive Tour
  | empty
  | node (first : Option Bid) (left right : Tour)
  deriving Inhabited

namespace Tour

def first : Tour → Option Bid
  | .empty => none
  | .node a _ _ => a

def left : Tour → Tour
  | .empty => .empty
  | .node _ l _ => l

def right : Tour → Tour
  | .empty => .empty
  | .node _ _ r => r

def branch (l r : Tour) := node (Bid.combine l.first r.first) l r

def put (a : Option Bid) : Nat → Nat → Tour → Meter Tour
  | 0, _, _ => ⟨.node a .empty .empty,1⟩
  | h+1, i, t =>
    if i%2 = 0 then
      let z := put a h (i/2) t.left
      ⟨branch z.out t.right,z.work+1⟩
    else
      let z := put a h (i/2) t.right
      ⟨branch t.left z.out,z.work+1⟩

theorem put_work (a : Option Bid) (h i : Nat) (t : Tour) :
    (put a h i t).work = h+1 := by
  induction h generalizing i t with
  | zero => rfl
  | succ h ih => rw [put]; split <;> simp [ih]

def get : Nat → Nat → Tour → Option Bid
  | 0, _, t => t.first
  | h+1, i, t => get h (i/2) (if i%2 = 0 then t.left else t.right)

def Valid : Nat → Tour → Prop
  | 0, _ => True
  | h+1, t => t.first = Bid.combine t.left.first t.right.first ∧
                Valid h t.left ∧ Valid h t.right

theorem init (h : Nat) : Valid h .empty := by
  induction h with
  | zero => trivial
  | succ h ih => exact ⟨rfl,ih,ih⟩

theorem vacant (h i : Nat) : get h i .empty = none := by
  induction h generalizing i with
  | zero => rfl
  | succ h ih => simp [get,left,right,ih]

variable {h i j : Nat} {t : Tour}

theorem Valid.put_ok (v : Valid h t) (a : Option Bid) (i : Nat) :
    Valid h (put a h i t).out := by
  induction h generalizing i t with
  | zero => exact True.intro
  | succ h ih =>
    rw [put]
    split
    · exact ⟨rfl,ih v.2.1 _,v.2.2⟩
    · exact ⟨rfl,v.2.1,ih v.2.2 _⟩

theorem get_put (hi : i < 2^h) (hj : j < 2^h) (t : Tour) (a : Option Bid) :
    get h j (put a h i t).out = if j = i then a else get h j t := by
  induction h generalizing i j t with
  | zero =>
    simp only [Nat.pow_zero] at hi hj
    rw [ite_eq_left (show j = i by omega)]
    rfl
  | succ h ih =>
    rw [Nat.pow_succ] at hi hj
    rw [put,get,get]
    have si : i/2 < 2^h := by omega
    have sj : j/2 < 2^h := by omega
    by_cases x : i%2 = 0 <;> by_cases y : j%2 = 0
    · have e : j/2 = i/2 ↔ j = i := by omega
      simp only [x,y,ite_true,branch,left,ih si sj,e]
    · have e : j ≠ i := by omega
      simp [x,y,e,branch,right]
    · have e : j ≠ i := by omega
      simp [x,y,e,branch,left]
    · have e : j/2 = i/2 ↔ j = i := by omega
      simp only [x,y,ite_false,branch,right,ih si sj,e]

theorem Valid.best (v : Valid h t) :
    Bid.Best (fun x => ∃ i, i < 2^h ∧ get h i t = some x) t.first := by
  induction h generalizing t with
  | zero =>
    apply (Bid.exact t.first).change
    simp [get]
  | succ h ih =>
    rw [v.1]
    apply ((ih v.2.1).merge (ih v.2.2)).change
    intro x
    rw [Nat.pow_succ]
    constructor
    · rintro (⟨i,hi,e⟩|⟨i,hi,e⟩)
      · refine ⟨2*i,by omega,?_⟩
        simpa [get] using e
      · refine ⟨2*i+1,by omega,?_⟩
        simp only [get,show (2*i+1)%2 ≠ 0 by omega,ite_false,show (2*i+1)/2=i by omega,e]
    · rintro ⟨i,hi,e⟩
      rw [get] at e
      by_cases even : i%2 = 0
      · rw [ite_eq_left even] at e
        exact .inl ⟨_,by omega,e⟩
      · rw [ite_eq_right even] at e
        exact .inr ⟨_,by omega,e⟩

end Tour
end Diameter
