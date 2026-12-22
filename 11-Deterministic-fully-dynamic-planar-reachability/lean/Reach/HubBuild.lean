module
public import Reach.HubGraph

@[expose] public section

/-! A costed representation counts every separate entry in each sparse block. Empty rows or columns still incur their full construction cost. -/
namespace Reach.Hub
open Alg Word
variable {I J K X Y Z : Type} {Γ : Env I} {Δ : Env J} {π : J → I}
  {n i j x y z k : Nat}
variable {A B : I → Wiring} {a : I → Nat} {L R : I → List (Nat × Nat)}
  {W T : Wiring}

structure Built (Γ : Env I) (A : I → Wiring) (a : I → Nat) : Prop where
  work : Makes Γ A a
  count : Soft Γ (fun i => volume (A i)) a

theorem Built.rev (v : Built Γ A a) : Built Γ (fun i => reverse (A i)) a :=
  ⟨v.work.second.pair v.work.first,v.count.weaken (by intro i; simp [reverse,volume,Nat.add_comm])⟩

theorem Built.get (v : Built Γ A a) (p : Link Γ Δ π) :
    Built Δ (fun j => A (π j)) (fun j => a (π j)) :=
  ⟨p.lift v.work,Soft.reindex p v.count⟩

theorem Built.first (v : Built Γ A a) : Soft Γ (fun i => (A i).1.length) a :=
  v.count.weaken (fun _ => Nat.le_add_right ..)

theorem Built.second (v : Built Γ A a) : Soft Γ (fun i => (A i).2.length) a :=
  v.count.weaken (fun _ => Nat.le_add_left ..)

theorem combine {U V : I → List X} [Store X] (l : Makes Γ U a) (r : Makes Γ V a)
    (b : Soft Γ (fun i => (U i).length) a) : Makes Γ (fun i => U i ++ V i) a := by
  apply l.join
  intro J Δ π p q
  apply (p.lift r).join
  intro K Ω ρ t u
  exact ((t.get q).append u).slow (Soft.reindex (p.compose t) b)

theorem tags (k : Nat) (q : Quick Γ L) (v : Soft Γ (fun i => (L i).length) a) :
    Makes Γ (fun i => (L i).map (tag k)) a :=
  (q.map (m:=fun _ => tag k) (fun _ _ _ _ _ w => w.first.pair ((constant _ k).code w.second))).slow v

theorem Built.plus (v : Built Γ A a) (u : Built Γ B a) :
    Built Γ (fun i => Hub.plus (A i) (B i)) a := by
  refine ⟨?_,(v.count.plus u.count).weaken (by intro i; simp [sum])⟩
  apply v.work.join
  intro J Δ π p l
  apply (p.lift u.work).join
  intro K Ω ρ t r
  have d := p.compose t
  have q := v.get d
  have e := u.get d
  have y := t.get l
  exact (combine (tags 0 y.first q.first) (tags 1 r.first e.first)
    (q.first.weaken (by intro i; simp))).pair
    (combine (tags 0 y.second q.second) (tags 1 r.second e.second)
      (q.second.weaken (by intro i; simp)))

theorem launch (q : Quick Γ A) : Makes Γ (fun i => graph (A i)) (fun i => volume (A i)) := by
  apply combine
  · exact (q.first.map (m:=fun _ (p : Nat × Nat) => (slot p.1,mid p.2)) (fun _ _ _ _ _ v =>
      ((constant _ 0).code v.first).pair ((constant _ 1).code v.second))).relax
      (fun _ => Nat.le_add_right ..)
  · exact (q.second.map (m:=fun _ (p : Nat × Nat) => (mid p.2,slot p.1)) (fun _ _ _ _ _ v =>
      ((constant _ 1).code v.second).pair ((constant _ 0).code v.first))).relax
      (fun _ => Nat.le_add_left ..)
  exact Soft.point (by intro i; simp [volume]; omega)

end Reach.Hub
