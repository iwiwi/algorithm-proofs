module

public import Interval.Regions

@[expose] public section

/-!
A frame's live jobs form a subtree with the same spatial routing
decisions. Its count field permits skipping all empty regions.
-/
namespace Interval.Direct

open OrderedKeys (Token Tree finish)

variable {τ : Domain}

inductive Owner (τ : Domain) where
  | empty
  | one (job : Job τ.T)
  | node (n : Nat) (left right : Owner τ)
deriving Inhabited

namespace Owner

def count : Owner τ → Nat
  | .empty => 0
  | .one _ => 1
  | .node n .. => n

def left : Owner τ → Owner τ
  | .node _ l _ => l
  | _ => .empty

def right : Owner τ → Owner τ
  | .node _ _ r => r
  | _ => .empty

def pair (l r : Owner τ) := node (l.count+r.count) l r

def jobs : Owner τ → Pool τ.T
  | .empty => []
  | .one j => [j]
  | .node n l r => if n = 0 then [] else l.jobs ++ r.jobs

/-- Calls and copying cells of the left hand side in append. -/
def cost : Owner τ → Nat
  | .empty | .one _ => 1
  | .node n l r => if n = 0 then 1 else 1 + l.cost + r.cost + l.count

def owns (i : Job τ.T) : Tree τ → Owner τ → Bool
  | .empty, u => decide (u.count ≠ 0)
  | .node _ x l r, u =>
    if leftOf x i then owns i l u.left else owns i r u.right

def Fits : Tree τ → Pool τ.T → Owner τ → Prop
  | .empty, p, u => u = .empty ∧ p = [] ∨ ∃ i, u = .one i ∧ p = [i]
  | .node _ x l r, p, u =>
    (u = .empty ∨ u = pair u.left u.right) ∧
    Fits l (lower x p) u.left ∧ Fits r (upper x p) u.right

variable {t l r : Tree τ} {u v : Owner τ} {p : Pool τ.T}
  {x : Token τ} {m : Nat}

theorem Fits.left (h : Fits (.node m x l r) p u) : Fits l (lower x p) u.left := h.2.1
theorem Fits.right (h : Fits (.node m x l r) p u) : Fits r (upper x p) u.right := h.2.2

theorem Fits.empty (t : Tree τ) : Fits t [] (.empty : Owner τ) := by
  induction t with
  | empty => exact .inl ⟨rfl,rfl⟩
  | node _ _ _ _ il ir => exact ⟨.inl rfl,il,ir⟩

theorem Fits.pair (a : Fits l (lower x p) u) (b : Fits r (upper x p) v) :
    Fits (.node m x l r) p (pair u v) := ⟨.inr rfl, a, b⟩

theorem Fits.count_eq (h : Fits t p u) : u.count = p.length := by
  induction t generalizing u p with
  | empty =>
    rcases h with ⟨rfl,rfl⟩ | ⟨i,rfl,rfl⟩ <;> rfl
  | node m x l r il ir =>
    have eq : u.count = u.left.count + u.right.count := by
      rcases h.1 with none | pair
      · rw [none]; rfl
      · exact congrArg count pair
    rw [eq, il h.left, ir h.right, parts_size]

theorem Fits.items (h : Fits t p u) (o : InOrder p) : u.jobs = p := by
  induction t generalizing u p with
  | empty =>
    rcases h with ⟨rfl,rfl⟩ | ⟨i,rfl,rfl⟩ <;> rfl
  | node m x l r il ir =>
    have use := h.count_eq
    by_cases zero : u.count = 0
    · rw [List.eq_nil_of_length_eq_zero (show p.length = 0 from use.symm.trans zero)]
      rcases h.1 with none | eq
      · rw [none]; rfl
      have en : u.left.count + u.right.count = 0 :=
        (congrArg count eq).symm.trans zero
      rw [eq, Owner.pair, jobs, ite_eq_left en]
    have eq := h.1.resolve_left fun e => zero (e ▸ rfl)
    have en : u.left.count + u.right.count ≠ 0 := fun e => zero ((congrArg count eq).trans e)
    rw [eq, Owner.pair, jobs, ite_eq_right en, il h.left (o.filter _), ir h.right (o.filter _),
      o.parts]

theorem Fits.bill (h : Fits t p u) : u.cost ≤ 1 + 3*(t.height+1)*p.length := by
  induction t generalizing u p with
  | empty =>
    rcases h with ⟨rfl,rfl⟩ | ⟨i,rfl,rfl⟩ <;> simp [cost]
  | node m x l r il ir =>
    have lc := il h.left
    have rc := ir h.right
    have ln := h.left.count_eq
    have rn := h.right.count_eq
    rcases h.1 with none | eq
    · rw [none,cost]; omega
    rw [eq, Owner.pair, cost]
    split
    · omega
    next nz =>
      have a := Nat.mul_le_mul_right (lower x p).length (Nat.mul_le_mul_left 3
        (show l.height+1 ≤ (Tree.node m x l r).height by rw [Tree.height]; omega))
      have b := Nat.mul_le_mul_right (upper x p).length (Nat.mul_le_mul_left 3
        (show r.height+1 ≤ (Tree.node m x l r).height by rw [Tree.height]; omega))
      rw [← parts_size x p, Nat.mul_succ 3, Nat.add_mul, Nat.mul_add]
      omega

theorem Fits.find {i : Job τ.T} {q : Pool τ.T} {X : Times τ} {z : Fence τ}
    (h : Fits t p u) (sub : p ⊆ q) (zone : Region X z t q) (mem : i ∈ q) :
    owns i t u = true ↔ i ∈ p := by
  induction t generalizing p q z u with
  | empty =>
    have single := zone.single mem
    rcases h with ⟨rfl,rfl⟩ | ⟨j,rfl,rfl⟩
    · simp [owns,count]
    · have eq := sub (List.mem_cons_self ..)
      rw [single,List.mem_singleton] at eq
      simp [owns,count,eq]
  | node m x l r il ir =>
    rw [owns]
    split
    next lt =>
      have test : finish i < x := of_decide_eq_true lt
      have smaller : lower x p ⊆ lower x q :=
        fun _ e => mem_lower.mpr ⟨sub (mem_lower.mp e).1,(mem_lower.mp e).2⟩
      rw [il h.left smaller zone.left (mem_lower.mpr ⟨mem,test⟩), mem_lower, and_iff_left test]
    next lt =>
      have test : x ≤ finish i := fun e => lt (decide_eq_true e)
      have smaller : upper x p ⊆ upper x q :=
        fun _ e => mem_upper.mpr ⟨sub (mem_upper.mp e).1,(mem_upper.mp e).2⟩
      rw [ir h.right smaller zone.right (mem_upper.mpr ⟨mem,test⟩), mem_upper, and_iff_left test]

end Owner
end Interval.Direct
