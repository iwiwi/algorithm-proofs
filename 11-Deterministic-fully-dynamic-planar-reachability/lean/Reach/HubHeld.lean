module
public import Reach.OutputWords

@[expose] public section

/-! Bounds on a published graph without a uniform bound on inputs of an earlier computation. -/
namespace Reach.Hub
open Alg Word
variable {I J K X Y Z : Type} {Γ : Env I} {Δ : Env J} {π : J → I}
  {n i j x y z k : Nat}

variable {A B : I → Wiring} {a b : I → Nat}

structure Held (Γ : Env I) (A : I → Wiring) (a : I → Nat) : Prop where
  codes : bounded Γ.size A
  count : Soft Γ (fun i => volume (A i)) a

theorem Held.get (v : Held Γ A a) (p : Link Γ Δ π) :
    Held Δ (fun j => A (π j)) (fun j => a (π j)) :=
  ⟨p.small v.codes,Soft.reindex p v.count⟩

theorem Held.more (v : Held Γ A a) (k : Soft Γ a b) : Held Γ A b :=
  ⟨v.codes,v.count.chain k⟩

theorem Held.plus (p : Held Γ A a) (q : Held Γ B a) :
    Held Γ (fun i => plus (A i) (B i)) a := by
  have c := p.codes.pair q.codes
  have t := Ext.last (Γ:=Γ) c
  have x : Built (Γ.ext c) A a := ⟨t.first.cost _,p.count⟩
  have y : Built (Γ.ext c) B a := ⟨t.second.cost _,q.count⟩
  have m := x.plus y
  exact ⟨m.work.bounded,m.count⟩

variable [Store X] [Store Y] {P : X → Y → Prop} {u : X → Nat} {v : Y → Nat}
  {L : I → List X} {R : I → List Y}

theorem Held.pack (D : Covering X Y P) (k : Fast u) (h : Fast v)
    (l : bounded Γ.size L) (r : bounded Γ.size R) (p : Soft Γ (fun i => (L i).length) a)
    (q : Soft Γ (fun i => (R i).length) a) :
    Held Γ (fun i => block D u v (L i) (R i)) a := by
  have t := Ext.last (Γ:=Γ) (l.pair r)
  have m := Hub.pack D (u:=u) (v:=v) (a:=a) @k @h t.first t.second p q
  exact ⟨m.work.bounded,m.count⟩

end Reach.Hub
