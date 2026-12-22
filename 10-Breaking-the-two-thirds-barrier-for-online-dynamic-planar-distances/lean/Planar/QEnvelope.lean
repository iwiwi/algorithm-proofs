module
public import Planar.QMinimum

@[expose] public section

namespace Planar.QMinimum
open Planar.QBisect

inductive Tree where
  | void
  | tip (i : Nat)
  | node (cut : Nat) (lo hi : Tree)
deriving Inhabited

namespace Tree

def rows : Tree → Set
  | .void => empty
  | .tip i => mark i
  | .node _ l r => union l.rows r.rows

def pick : Tree → Nat → Option Nat
  | .void,_ => none
  | .tip i,_ => some i
  | .node c l r,k => if c ≤ k then l.pick k else r.pick k

def route : Tree → Nat → List Bool
  | .void,_ | .tip _,_ => []
  | .node c l r,k => if c ≤ k then true::l.route k else false::r.route k

def height : Tree → Nat
  | .void | .tip _ => 0
  | .node _ l r => max l.height r.height + 1

def width : Tree → Nat
  | .void | .tip _ => 1
  | .node _ l r => l.width + r.width + 1

def Good (t : Tree) (d : Score) (m : Nat) :=
  ∀ k, k < m → Min d t.rows k (t.pick k)

def test (d : Score) (l r : Tree) (k : Nat) := leftWins d k (l.pick k) (r.pick k)
def combine (d : Score) (m : Nat) (l r : Tree) :=
  node (find (test d l r) m).1 l r

variable {d e : Score} {n m k a b i j c h : Nat} {l r t : Tree}

theorem route_len (t : Tree) (k : Nat) : (route t k).length ≤ t.height := by
  induction t with
  | void | tip => exact Nat.le_refl _
  | node c l r il ir =>
    rw [route,height]
    split <;> rw [List.length_cons] <;> omega

theorem Good.empty (d : Score) (m : Nat) : void.Good d m := fun _ _ _ a => a

theorem Good.tip (d : Score) (m i : Nat) : (Tree.tip i).Good d m :=
  fun k _ => Win.one _ i k

theorem Good.transfer (p : t.Good d m) (same : ∀ i, t.rows i → ∀ k < m, d i k = e i k) :
    t.Good e m :=
  fun k h => Min.same (p k h) (fun _ => Iff.rfl) (fun _ u => same _ u k h)

theorem Good.split (u : l.Good d m) (v : r.Good d m) (M : Monge d n m)
    (ord : Earlier l.rows r.rows) (tiny : Small r.rows n) :
    Split (test d l r) 0 m (m.log2+1) (find (test d l r) m) := by
  apply found
  intro i j _ lt b
  exact increasing (u i (by omega)) (v i (by omega)) (u j b) (v j b) M ord tiny lt b

theorem Good.combine (u : l.Good d m) (v : r.Good d m) (M : Monge d n m)
    (ord : Earlier l.rows r.rows) (tiny : Small r.rows n) :
    (Tree.combine d m l r).Good d m := by
  intro k h
  have e := (u.split v M ord tiny).cut k (Nat.zero_le _) h
  unfold Tree.combine
  rw [pick,rows]
  split
  · exact left_true (u _ h) (v _ h) ord (e.mpr ‹_›)
  · exact left_false (u _ h) (v _ h) (mt e.mp ‹_›)

def span (t : Tree) (a b : Nat) := ∀ i, t.rows i → a ≤ i ∧ i < b

theorem span.adjacent (x : l.span a c) (y : r.span c b) : Earlier l.rows r.rows :=
  fun _ _ p q => Nat.lt_of_lt_of_le (x _ p).2 (y _ q).1

theorem span.small (x : t.span a b) (u : b ≤ n) : Small t.rows n :=
  fun _ p => Nat.lt_of_lt_of_le (x _ p).2 u

theorem span.combine (x : l.span a c) (y : r.span c b)
    (u : a ≤ c) (v : c ≤ b) : (Tree.combine d m l r).span a b := by
  intro i p
  rcases p with z|z
  · have := x _ z;omega
  · have := y _ z;omega

/-- Empty subtrees may occur at any height. A singleton tip occurs
    only at a terminal range. -/
inductive Built (d : Score) (m : Nat) : Tree → Nat → Nat → Prop where
  | void (a b : Nat) : Built d m Tree.void a b
  | tip (a : Nat) : Built d m (Tree.tip a) a (a+1)
  | branch {a b c : Nat} {l r : Tree} (long : a+1 < b) (good : (Tree.node c l r).Good d m)
      (left : Built d m l a ((a+b)/2)) (right : Built d m r ((a+b)/2) b) :
      Built d m (Tree.node c l r) a b

theorem Built.sound (p : Built d m t a b) : t.Good d m := by
  cases p with
  | void => exact Good.empty d m
  | tip => exact Good.tip d m _
  | branch _ u => exact u

theorem Built.range (p : Built d m t a b) : t.span a b := by
  induction p with
  | void => exact fun _ h => False.elim h
  | tip => exact fun i (e : i = _) => by omega
  | branch _ _ _ _ u v =>
    intro i x
    rcases x with z|z
    · have := u _ z;omega
    · have := v _ z;omega

theorem Built.tall (p : Built d m t a b) (size : b-a ≤ 2^h) : t.height ≤ h := by
  induction p generalizing h with
  | void | tip => exact Nat.zero_le _
  | branch _ _ _ _ u v =>
    cases h with
    | zero => rw [Nat.pow_zero] at size;omega
    | succ h =>
      rw [Nat.pow_succ] at size
      rw [height]
      exact Nat.succ_le_succ (Nat.max_le.mpr ⟨u (by omega),v (by omega)⟩)

theorem Built.wide (p : Built d m t a b) (pos : a < b) : t.width+1 ≤ 2*(b-a) := by
  induction p with
  | void | tip => rw [width];omega
  | branch _ _ _ _ u v =>
    rw [width]
    have := u (by omega)
    have := v (by omega)
    omega

theorem Built.transfer (p : Built d m t a b)
    (same : ∀ i, t.rows i → ∀ k < m, d i k = e i k) : Built e m t a b := by
  induction p with
  | void => exact .void ..
  | tip => exact .tip ..
  | branch s g _ _ u v =>
    exact .branch s (g.transfer same)
      (u (fun i z => same i (.inl z))) (v (fun i z => same i (.inr z)))

theorem Built.fuse (u : Built d m l a ((a+b)/2)) (v : Built d m r ((a+b)/2) b)
    (long : a+1 < b) (bound : b ≤ n) (M : Monge d n m) :
    Built d m (Tree.combine d m l r) a b :=
  .branch long (u.sound.combine v.sound M (u.range.adjacent v.range) (v.range.small bound)) u v

end Tree
end Planar.QMinimum
