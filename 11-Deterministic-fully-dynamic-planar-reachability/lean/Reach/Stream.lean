module
public import Reach.ServeOps

@[expose] public section

/-! A conditional end-to-end statement in the abstract table
model, quantified over the input graphs of the RAM target. -/
namespace Reach.Pairs.Provider
open Thirds Tape Flux Ports Cost Model
variable {n j t r h : Nat} {X Y : Graph n}
variable (P : Provider n r h) (m : Method n)

inductive Stream : {X : Graph n} → P.Active X → Nat → Nat → Prop where
  | done {X : Graph n} (a : P.Active X) : Stream a 0 0
  | op {X : Graph n} {a : P.Active X} {j t} (p : planar X) (o : Op n)
      (q : planar (after X o)) :
      Stream (P.serve m a p o q).active j t →
      Stream a (j+1) (t+(P.serve m a p o q).time)

theorem traffic {a : P.Active X} (f : P.Stream m a j t) :
    t ≤ a.credit + j*((r+1)*charge n) := by
  induction f with
  | done => exact Nat.zero_le _
  | @op X a j t p o q _ ih =>
    have v := (P.serve_ok m a p o q).2.2
    rw [Nat.succ_mul]
    omega

def Certified :=
  (∀ {X : Graph n} (p : planar X),
    bound n 1 1 coldRate 3 (P.start m p).2 ∧
    ∀ j t, P.Stream m (P.start m p).1 j t →
      bound n 1 2 (2*((h+j*(r+1))*operationRate)) 5 t) ∧
  ∀ {X : Graph n} (a : P.Active X) (p : planar X) (o : Op n) (q : planar (after X o)),
    let b := P.serve m a p o q
    P.ok a o b ∧ bound n 1 1 (2*(price*4^3*6)) 3 (a.x.bytes+b.active.x.bytes)

theorem online : P.Certified m := by
  constructor
  · intro X p
    obtain ⟨l,q⟩ := P.initial m p
    refine ⟨l,?_⟩
    intro j t f
    have w := Nat.le_trans (P.traffic m f) (Nat.add_le_add_right q _)
    rw [← Nat.mul_assoc,← Nat.add_mul,charge,← Nat.mul_assoc] at w
    exact unit_bound w
  intro X a p o q
  exact ⟨P.serve_ok m a p o q,a.x.peak _⟩

theorem choose (pos : 0 < n) :
    ∃ f : Method n, ∀ r h (Q : Provider n r h), Q.Certified f :=
  ⟨method pos,fun _ _ Q => Q.online _⟩

end Reach.Pairs.Provider
