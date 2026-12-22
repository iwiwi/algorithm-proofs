module
public import Planar.QEnvelope

@[expose] public section

namespace Planar.QMinimum.Tree
open Planar.QBisect Planar.Credit

def left : Tree → Tree
  | .node _ l _ => l
  | _ => .void

def right : Tree → Tree
  | .node _ _ r => r
  | _ => .void

variable {d e : Score} {n m a b i j k h : Nat} {l r t : Tree} {z : Bool}

theorem Built.left_part (p : Built d m t a b) (long : a+1 < b) :
    Built d m t.left a ((a+b)/2) := by
  cases p with
  | void => exact .void _ _
  | tip => omega
  | branch _ _ u => exact u

theorem Built.right_part (p : Built d m t a b) (long : a+1 < b) :
    Built d m t.right ((a+b)/2) b := by
  cases p with
  | void => exact .void _ _
  | tip => omega
  | branch _ _ _ u => exact u

theorem Built.parts (p : Built d m t a b) (long : a+1 < b) :
    t.rows i ↔ t.left.rows i ∨ t.right.rows i := by
  cases p with
  | void => exact iff_of_false id (fun u => u.elim id id)
  | tip => omega
  | branch => exact Iff.rfl

def flag (i : Nat) (z : Bool) := if z then Tree.tip i else Tree.void

def change (d : Score) (m i : Nat) (z : Bool) : Nat → Nat → Nat → Tree → Tree
  | 0,_,_,_ => flag i z
  | h+1,a,b,t =>
    if a+1 < b then
      let c := (a+b)/2
      if i < c then combine d m (change d m i z h a c t.left) t.right
      else combine d m t.left (change d m i z h c b t.right)
    else flag i z

def Edit (e : Score) (m i : Nat) (z : Bool) (a b : Nat) (t w : Tree) :=
  Built e m w a b ∧ (∀ j, w.rows j ↔ (j=i ∧ z=true) ∨ (j ≠ i ∧ t.rows j))

theorem terminal (lo : a ≤ i) (hi : i < b) (short : b ≤ a+1) (p : Built d m t a b) :
    Edit e m i z a b t (flag i z) := by
  have : b = a+1 := by omega
  have : i = a := by omega
  subst b i
  have single : ∀ j, t.rows j → j=a := fun j x => by have := p.range _ x;omega
  cases z
  · exact ⟨.void _ _,fun j => iff_of_false id (by
      rintro (⟨_,no⟩|⟨ne,q⟩)
      · contradiction
      · exact ne (single _ q))⟩
  · refine ⟨.tip _,fun j => ⟨fun eq => .inl ⟨eq,rfl⟩,?_⟩⟩
    rintro (⟨eq,_⟩|⟨ne,q⟩)
    · exact eq
    · exact False.elim (ne (single _ q))

def Apart (d e : Score) (i m : Nat) := ∀ j, j ≠ i → ∀ k < m, d j k = e j k

theorem Apart.self (d : Score) (i m) : Apart d d i m := fun _ _ _ _ => rfl

theorem Built.edit (p : Built d m t a b) (M : Monge e n m) (u : Apart d e i m)
    (lo : a ≤ i) (hi : i < b) (big : b ≤ n) (size : b-a ≤ 2^h) (z : Bool) :
    Edit e m i z a b t (change e m i z h a b t) := by
  induction h generalizing t a b with
  | zero => exact terminal lo hi (by rw [Nat.pow_zero] at size;omega) p
  | succ h ih =>
    rw [change]
    by_cases long : a+1 < b
    · rw [ite_eq_left long]
      dsimp only
      rw [Nat.pow_succ] at size
      have l := p.left_part long
      have r := p.right_part long
      by_cases test : i < (a+b)/2
      · rw [ite_eq_left test]
        obtain ⟨q,y⟩ := ih l lo test (by omega) (by omega)
        have ne : ∀ j, t.right.rows j → j ≠ i := fun j v => by have := r.range j v;omega
        refine ⟨q.fuse (r.transfer fun j v => u _ (ne _ v)) long big M,?_⟩
        intro j
        rw [combine,rows,union,y,p.parts long]
        specialize ne j
        grind
      · rw [ite_eq_right test]
        obtain ⟨q,y⟩ := ih r (by omega) hi big (by omega)
        have ne : ∀ j, t.left.rows j → j ≠ i := fun j v => by have := l.range j v;omega
        refine ⟨(l.transfer fun j v => u _ (ne _ v)).fuse q long big M,?_⟩
        intro j
        rw [combine,rows,union,y,p.parts long]
        specialize ne j
        grind
    · rw [ite_eq_right long]
      exact terminal lo hi (by omega) p

/-- Ordered pair of actual descent traces for one switch probe. -/
def scans (l r : Tree) (k : Nat) := (l.route k).length+(r.route k).length+3
def fuseCost (d : Score) (m : Nat) (l r : Tree) :=
  total (scans l r) (find (test d l r) m).2 + 1
def joinRate (m h : Nat) := (m.log2+1)*(h+h+3)+1

theorem fuse_bound (u : Built d m l a ((a+b)/2)) (v : Built d m r ((a+b)/2) b)
    (big : b ≤ n) (M : Monge d n m) (size : b-a ≤ 2^(h+1)) :
    fuseCost d m l r ≤ joinRate m h := by
  rw [Nat.pow_succ] at size
  have good := u.sound.split v.sound M (u.range.adjacent v.range) (v.range.small big)
  unfold fuseCost joinRate
  have p := u.tall (h:=h) (by omega)
  have q := v.tall (h:=h) (by omega)
  have e := total_le (find (test d l r) m).2 (scans l r) (fun _ => h+h+3)
    (by intro k _; unfold scans;have := l.route_len k;have := r.route_len k;omega)
  rw [total_const,Nat.mul_comm] at e
  exact Nat.succ_le_succ (Nat.le_trans e (Nat.mul_le_mul_right _ good.len))


/-- The list is an execution trace of sibling merges in return order.
    The final element of each nonempty trace is its result's top merge. -/
def merges (d : Score) (m i : Nat) (z : Bool) : Nat → Nat → Nat → Tree → List (Tree × Tree)
  | 0,_,_,_ => []
  | h+1,a,b,t =>
    if a+1 < b then
      let c := (a+b)/2
      if i < c then
        merges d m i z h a c t.left ++ [(change d m i z h a c t.left,t.right)]
      else merges d m i z h c b t.right ++ [(t.left,change d m i z h c b t.right)]
    else []

def weight (e : Score) (m : Nat) (w : Tree × Tree) := fuseCost e m w.1 w.2 + 1

theorem rate_mono (m h : Nat) : joinRate m h ≤ joinRate m (h+1) :=
  Nat.succ_le_succ (Nat.mul_le_mul_left _ (by omega : h+h+3 ≤ h+1+(h+1)+3))

theorem Built.trace (p : Built d m t a b) (M : Monge e n m) (u : Apart d e i m)
    (lo : a ≤ i) (hi : i < b) (big : b ≤ n) (size : b-a ≤ 2^h) (z : Bool) :
    total (weight e m) (merges e m i z h a b t) ≤ h*(joinRate m h+1) := by
  induction h generalizing t a b with
  | zero => exact Nat.zero_le _
  | succ h ih =>
    rw [merges]
    split
    · rename_i long
      have small := size
      rw [Nat.pow_succ] at small
      have l := p.left_part long
      have r := p.right_part long
      refine Nat.le_trans ?_ (Nat.mul_le_mul_left (h+1) (Nat.succ_le_succ (rate_mono m h)))
      rw [Nat.succ_mul]
      dsimp only
      split
      · rename_i w
        have short : (a+b)/2-a ≤ 2^h := by omega
        have ne : ∀ j, t.right.rows j → j ≠ i := fun j v => by have := r.range j v;omega
        have q := (l.edit M u lo w (by omega) short z).1
        have v := r.transfer fun j f => u _ (ne j f)
        rw [QPiece.total_append,total,total,Nat.add_zero]
        exact Nat.add_le_add (ih l lo w (by omega) short)
          (Nat.succ_le_succ (fuse_bound q v big M size))
      · have short : b-(a+b)/2 ≤ 2^h := by omega
        have ne : ∀ j, t.left.rows j → j ≠ i := fun j v => by have := l.range j v;omega
        have q := (r.edit M u (by omega) hi big short z).1
        have v := l.transfer fun j f => u _ (ne j f)
        rw [QPiece.total_append,total,total,Nat.add_zero]
        exact Nat.add_le_add (ih r (by omega) hi big short)
          (Nat.succ_le_succ (fuse_bound v q big M size))
    · exact Nat.zero_le _

end Planar.QMinimum.Tree
