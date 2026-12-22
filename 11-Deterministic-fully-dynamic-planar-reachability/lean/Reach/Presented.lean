module
public import Reach.PlaneSequence
public import Reach.Method

@[expose] public section

/-! Combine a dynamic embedding provider with the abstract index.
The provider receives only the graph, its own current state and
the next legal update. It has no access to the query endpoints.
An initial potential is permitted. -/
namespace Reach.Pairs
open Thirds Tape Flux Ports Cost Model
variable {n k i t r h : Nat} {X Y : Graph n}

structure Provider (n r h : Nat) : Type 2 where
  State : Graph n → Type 1
  view : ∀ {X}, State X → Atlas X
  pot : ∀ {X}, State X → Nat
  first : ∀ {X}, planar X → State X
  lead : ∀ {X} (p : planar X), pot (first p) ≤ h
  move : ∀ {X}, State X → planar X → ∀ o : Op n, o.kind ≠ .ask →
    planar (after X o) → State (after X o) × Nat
  legal : ∀ {X} (s : State X) (p : planar X) (o : Op n) (u : o.kind ≠ .ask)
      (q : planar (after X o)),
    let v := move s p o u q
    PlaneSteps (view s) (view v.1) v.2 ∧ v.2 + pot v.1 ≤ pot s + r

namespace Provider
variable (P : Provider n r h) (m : Method n)

structure Active (X : Graph n) where
  state : P.State X
  x : Index (P.view state)

def Active.credit {P : Provider n r h} (a : P.Active X) :=
  P.pot a.state * charge n + a.x.age * deposit n

def start (p : planar X) : P.Active X × Nat :=
  let a := m.first (P.view (P.first p))
  (⟨_,a.1⟩,a.2)

theorem initial (p : planar X) :
    bound n 1 1 coldRate 3 (P.start m p).2 ∧ (P.start m p).1.credit ≤ h*charge n := by
  exact ⟨cold_linear (m.load _),by
    change _ + (m.first _).1.age*_ ≤ _
    rw [(m.load _).1,Nat.zero_mul,Nat.add_zero]
    exact Nat.mul_le_mul_right _ (P.lead _)⟩

def update (a : P.Active X) (p : planar X) (o : Op n) (u : o.kind ≠ .ask)
    (q : planar (after X o)) : P.Active (after X o) × Nat :=
  let y := m.move a.x (P.legal a.state p o u q).1.budget
  (⟨_,y.1⟩,y.2)

theorem change (a : P.Active X) (p : planar X) (o : Op n) (u : o.kind ≠ .ask)
    (q : planar (after X o)) :
    let b := P.update m a p o u q
    rebuildOrUpdate a.x b.1.x (P.move a.state p o u q).2 b.2 ∧
    b.2 + b.1.credit ≤ a.credit + r*charge n := by
  have step := m.step a.x (P.legal a.state p o u q).1.budget
  refine ⟨step.1,?_⟩
  have k : priceMark n ≤ charge n := by
    rw [charge,operationRate,Nat.add_mul]; exact Nat.le_add_right _ _
  have s := Nat.mul_le_mul_right (charge n) (P.legal a.state p o u q).2
  have w := Nat.mul_le_mul_left (P.move a.state p o u q).2 k
  have t := step.2
  simp only [Nat.add_mul] at s
  dsimp only [Active.credit,update] at *
  omega

end Provider
end Reach.Pairs
