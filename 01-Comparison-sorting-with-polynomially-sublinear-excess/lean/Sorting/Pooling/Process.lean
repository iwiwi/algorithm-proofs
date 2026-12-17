module

public import Sorting.Pooling.Convert

@[expose] public section

/-!
# Processing disjoint groups while retaining a reserve of unused labels
-/

namespace Sorting.Pooling
open Finset

noncomputable section


open scoped Classical

structure Lot (I A : Type) where
  z : I → Span
  u : Finset I
  f : I → A
  v : Finset I

structure Process (A D : Type) [Fintype A] [Fintype D] where
  B : ℝ
  price : ℝ
  extra : ℝ
  error : ℝ
  group : ℝ
  scale : ℝ
  pp : 0 ≤ price
  ep : 0 ≤ error
  gp : 0 ≤ group
  sp : 0 < scale
  pre : A → Span → Prop
  post : D → Span → Prop
  k : A → D → ℝ
  kernel : Kernel k
  plan : A → ℝ
  aim : D → ℝ
  nn : ∀ d, 0 ≤ aim d
  covers : aim ≤ move plan k

structure StateOf (I D : Type) extends Lot I D where
  left : Finset I

structure Act (I D : Type) where
  u : Finset I
  v : Finset I
  z : I → Span
  sent : Finset I
  f : I → D

variable {I A D Q Ω : Type} {B : ℝ} {z : I → Span} {g : I → Ω → ℝ}

def Good (B : ℝ) (g : I → Ω → ℝ) (ω : Ω) (z : I → Span) (i : I) :=
  Ready B (z i) ∧ (z i).Has (g i ω)

def Proper (B : ℝ) (g : I → Ω → ℝ) (ω : Ω) (z : I → Span) := ∀ i, Good B g ω z i

def total [Fintype I] (B : ℝ) (z : I → Span) := ∑ i, (z i).fee B theta
def bill (B : ℝ) (z y : I → Span) (u : Finset I) :=
  ∑ i ∈ u, ((y i).fee B theta - (z i).fee B theta)

def Lot.counts (a : Lot I A) := tally a.f a.u
def Lot.has (a : Lot I A) (p : A → Span → Prop) := ∀ i ∈ a.u, p (a.f i) (a.z i)

def Lot.Retained (a : Lot I A) (y : Lot I D) :=
  y.u ⊆ a.u ∧ y.v ⊆ a.v ∧ Disjoint y.u y.v ∧
    (∀ i ∈ y.v, y.z i = a.z i) ∧ ∀ i, i ∉ a.u → i ∉ a.v → y.z i = a.z i

variable [Fintype A] [Fintype D]

namespace Process
variable (r : Process A D) (a : Lot I A)

def Fits := Disjoint a.u a.v ∧ a.has r.pre ∧ a.counts ≤ r.plan

def Outcome [DecidableEq I] (g : I → Ω → ℝ) (u v : Finset I) (w : D → ℝ)
    (ω : Ω) (o : Act I D) (d : ℕ) : Prop :=
  o.u ⊆ u ∧ o.v ⊆ v ∧ 0 < o.u.card+o.v.card ∧ (o.u.card:ℝ) ≤ r.group ∧
  o.sent ⊆ o.u ∧ (∀ i ∈ o.u ∪ o.v, Good r.B g ω o.z i) ∧
  (∀ i ∈ o.sent, r.post (o.f i) (o.z i)) ∧
  (d:ℝ) + bill r.B a.z o.z (o.u ∪ o.v) + r.extra*o.v.card ≤ r.error*o.u.card +
    r.price*((∑ i ∈ o.sent, w (o.f i)) - ∑ i ∈ o.u, value w (r.k (a.f i)))

def Rules [DecidableEq I] (f : Ω → Q → Bool) (P : Ω → Prop) (g : I → Ω → ℝ)
    (stop : Finset I → Finset I → Prop) : Prop :=
  ∀ u ⊆ a.u, ∀ v ⊆ a.v, ¬ stop u v → ∀ w : D → ℝ, (∀ i, In01 (w i)) →
    Game f P (r.Outcome a g u v w)

def Valid (g : I → Ω → ℝ) (ω : Ω) (s : StateOf I D) :=
  Proper r.B g ω s.z ∧ a.Retained s.toLot ∧ s.toLot.has r.post ∧
  s.left ⊆ a.u ∧ Disjoint s.left s.u ∧ (∀ i ∈ s.left, s.z i = a.z i)

def stream [Fintype I] (g : I → Ω → ℝ) (stop : Finset I → Finset I → Prop) :
    Stream A D (StateOf I D) Ω where
  k := r.k
  kernel := r.kernel
  valid := r.Valid a g
  done := fun s => stop s.left s.v
  rank := fun s => s.left.card + s.v.card
  left := fun s => tally a.f s.left
  made := fun s => s.toLot.counts
  charge := fun s => total r.B s.z - r.extra*s.v.card
  price := r.price
  error := r.error
  group := r.group
  scale := r.scale
  pp := r.pp
  ep := r.ep
  gp := r.gp
  sp := r.sp
  left_nn := fun _ _ => Nat.cast_nonneg _

variable [DecidableEq I]
def update (s : StateOf I D) (o : Act I D) : StateOf I D where
  z i := if i ∈ o.u ∪ o.v then o.z i else s.z i
  u := s.u ∪ o.sent
  f i := if i ∈ o.sent then o.f i else s.f i
  v := s.v \ o.v
  left := s.left \ o.u

end Process

end
end Sorting.Pooling
