module
public import Planar.QPatch

@[expose] public section

namespace Planar.QMinimum.Cache
open Tree

def paintCost (s : Tree) : Option Nat → Nat
  | none => 1
  | some i => (s.route i).length+2

def pushCost (t : Tree) : Cache → Nat
  | .one i _ => paintCost t.left (some i) + paintCost t.right (some i)
  | .clear | .fork .. => 1

/-- The two disjoint tests, a covered test, the actual lazy pushes,
    the recursive calls and one minimum combination. -/
def cost (l r : Nat) (z : Option Nat) : Nat → Nat → Nat → Tree → Tree → Cache → Nat
  | 0,a,b,_,s,_ => if outside l r a b then 1 else 1+paintCost s z
  | h+1,a,b,t,s,w =>
    if outside l r a b then 1 else if covered l r a b then 2+paintCost s z else
      let c := (a+b)/2
      let (u,v) := push t w
      3 + pushCost t w + cost l r z h a c t.left s.left u +
        cost l r z h c b t.right s.right v

def cut (x a b : Nat) := if a < x ∧ x < b then 1 else 0
def ends (l r a b : Nat) := cut l a b + cut r a b
def budget (h : Nat) := 2*h+7
def cap (h : Nat) := (4*h+1)*budget h

variable {l r a b k h H : Nat} {t s : Tree} {w : Cache} {z : Option Nat}

theorem paint_bound (u : s.height ≤ H) : paintCost s z ≤ H+2 := by
  cases z with
  | none => simp [paintCost]
  | some i => exact Nat.add_le_add_right (Nat.le_trans (s.route_len i) u) _

theorem heights (u : t.height ≤ H) : t.left.height ≤ H ∧ t.right.height ≤ H := by
  cases t <;> simp only [left,right,height] at * <;> omega

theorem push_bound (u : t.height ≤ H) : pushCost t w ≤ 2*H+4 := by
  cases w with
  | clear | fork => rw [pushCost];omega
  | one i =>
    rw [pushCost]
    have x := paint_bound (z:=some i) (heights u).1
    have y := paint_bound (z:=some i) (heights u).2
    omega

theorem cut_split (x : Nat) : cut x a ((a+b)/2) + cut x ((a+b)/2) b ≤ cut x a b := by
  unfold cut
  split <;> split <;> split <;> omega

theorem ends_split : ends l r a ((a+b)/2)+ends l r ((a+b)/2) b ≤ ends l r a b := by
  have := cut_split (a:=a) (b:=b) l
  have := cut_split (a:=a) (b:=b) r
  unfold ends
  omega

theorem interior (u : ¬outside l r a b) (v : ¬covered l r a b) : 1 ≤ ends l r a b := by
  unfold outside at u
  unfold covered at v
  unfold ends cut
  split <;> split <;> omega

theorem cost_by_ends (u : t.height ≤ H) (v : s.height ≤ H) :
    cost l r z h a b t s w ≤ (1+2*h*ends l r a b)*budget H := by
  have b₀ := paint_bound (z:=z) v
  have b₁ := push_bound (w:=w) u
  induction h generalizing a b t s w with
  | zero =>
    simp only [cost,Nat.mul_zero,Nat.zero_mul,Nat.add_zero,Nat.one_mul,budget]
    split <;> omega
  | succ h ih =>
    have low : budget H ≤ (1+2*(h+1)*ends l r a b)*budget H :=
      by rw [Nat.add_mul,Nat.one_mul];omega
    rw [cost]
    split
    · exact Nat.le_trans (by unfold budget;omega : 1 ≤ budget H) low
    split
    · exact Nat.le_trans (by unfold budget;omega) low
    rename_i q d
    dsimp only
    obtain ⟨x,y⟩ := heights u
    obtain ⟨p,e⟩ := heights v
    have m := ih (a:=a) (b:=(a+b)/2) (w:=(push t w).1) x p (paint_bound p) (push_bound x)
    have n := ih (a:=(a+b)/2) (b:=b) (w:=(push t w).2) y e (paint_bound e) (push_bound y)
    have bu : 3+pushCost t w ≤ 1*budget H := by unfold budget;omega
    refine Nat.le_trans (Nat.add_le_add (Nat.add_le_add bu m) n) ?_
    rw [←Nat.add_mul,←Nat.add_mul]
    apply Nat.mul_le_mul_right
    have aux := Nat.mul_le_mul_left (2*h) (ends_split (l:=l) (r:=r) (a:=a) (b:=b))
    rw [Nat.mul_add] at aux
    rw [Nat.mul_succ 2 h,Nat.add_mul]
    have := interior q d
    omega

theorem cost_bound (u : t.height ≤ h) (v : s.height ≤ h) :
    cost l r z h a b t s w ≤ cap h := by
  refine Nat.le_trans (cost_by_ends u v) (Nat.mul_le_mul_right _ ?_)
  have b : ends l r a b ≤ 2 := by unfold ends cut;split <;> split <;> omega
  have := Nat.mul_le_mul_left (2*h) b
  omega

end Planar.QMinimum.Cache
