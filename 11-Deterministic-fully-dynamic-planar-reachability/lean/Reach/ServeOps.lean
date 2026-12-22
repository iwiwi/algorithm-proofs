module
public import Reach.Presented

@[expose] public section

/-! Query and update use the operation semantics from Target.
The question branch does not call the embedding provider. -/
namespace Reach.Pairs.Provider
open Thirds Tape Flux Ports Cost Model
variable {n k i t r h : Nat} {X Y : Graph n}
variable (P : Provider n r h) (m : Method n)

structure Output (P : Provider n r h) (X : Graph n) where
  active : P.Active X
  time : Nat
  bit : Nat

def changed (a : P.Active X) (p : planar X) (o : Op n) (u : o.kind ≠ .ask)
    (q : planar (after X o)) : Output P (after X o) :=
  let b := P.update m a p o u q
  ⟨b.1,b.2,0⟩

noncomputable def serve (a : P.Active X) (p : planar X) (o : Op n) (q : planar (after X o)) :
    Output P (after X o) :=
  match o with
  | ⟨.ask,u,v⟩ =>
    let d := a.x.directory.ask u v
    ⟨a,d.2,d.1.toNat⟩
  | ⟨.insert,u,v⟩ => P.changed m a p ⟨.insert,u,v⟩ (fun e => nomatch e) q
  | ⟨.delete,u,v⟩ => P.changed m a p ⟨.delete,u,v⟩ (fun e => nomatch e) q

def ok (a : P.Active X) (o : Op n) (b : Output P (after X o)) :=
  Model.answer X o b.bit ∧
  (o.kind = .ask → bound n 1 2 lookupCost 4 b.time) ∧
  b.time + b.active.credit ≤ a.credit + (r+1)*charge n

theorem changed_ok (a : P.Active X) (p : planar X) (o : Op n) (u : o.kind ≠ .ask)
    (q : planar (after X o)) :
    P.ok a o (P.changed m a p o u q) :=
  ⟨fun e => (u e).elim,fun e => (u e).elim,by
    have z := (P.change m a p o u q).2
    rw [Nat.succ_mul]
    exact Nat.le_trans z (Nat.add_le_add_left (Nat.le_add_right _ _) _)⟩

theorem serve_ok (a : P.Active X) (p : planar X) (o : Op n) (q : planar (after X o)) :
    P.ok a o (P.serve m a p o q) := by
  rcases o with ⟨(_|_|_),u,v⟩
  · exact P.changed_ok m a p ⟨.insert,u,v⟩ (fun e => nomatch e) q
  · exact P.changed_ok m a p ⟨.delete,u,v⟩ (fun e => nomatch e) q
  have m := a.x.answer u v
  have u1 (d : Bool) : d.toNat ≤ 1 ∧ (d.toNat = 1 ↔ d = true) := by
    cases d <;> decide
  have z := u1 (a.x.directory.ask u v).1
  refine ⟨fun _ => ⟨z.1,z.2.trans m.2.2⟩,fun _ => m.2.1,?_⟩
  have k := normal m.2.1
  have w : charge n = priceMark n + lookupCost*units n 5 := by
    rw [charge,operationRate,Nat.add_mul,priceMark]
  dsimp only [serve]
  rw [Nat.succ_mul]
  change (a.x.directory.ask u v).2 + a.credit ≤ a.credit + (r * charge n + charge n)
  omega

end Reach.Pairs.Provider
