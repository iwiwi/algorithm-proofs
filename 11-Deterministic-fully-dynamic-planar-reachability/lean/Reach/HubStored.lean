module
public import Reach.PivotMake
public import Reach.HubBlock

@[expose] public section

/-! Separate budgets for construction work and the number of published incidences. -/
namespace Reach.Hub
open Alg Word
variable {I J K X Y Z : Type} {Γ : Env I} {Δ : Env J} {π : J → I}
  {n i j x y z k : Nat}

variable {A B : I → Wiring} {a b c d : I → Nat}

structure Stored (Γ : Env I) (A : I → Wiring) (a b : I → Nat) : Prop where
  work : Makes Γ A a
  count : Soft Γ (fun i => volume (A i)) b

theorem Stored.run (q : Stored Γ A a b) (h : Soft Γ b a) : Built Γ A a :=
  ⟨q.work,q.count.chain h⟩

theorem Stored.budget (q : Stored Γ A a b) (h : Soft Γ a c) (t : Soft Γ b d) :
    Stored Γ A c d :=
  ⟨q.work.slow h,q.count.chain t⟩

theorem Stored.plus (p : Stored Γ A a b) (q : Stored Γ B a b) (h : Soft Γ b a) :
    Stored Γ (fun i => plus (A i) (B i)) a b :=
  ⟨((p.run h).plus (q.run h)).work,
    (p.count.plus q.count).weaken (by intro i; rw [sum]; exact Nat.le_refl _)⟩

theorem Stored.stage [Store X] {F : I → X} (p : Makes Γ F a)
    (h : ∀ {J : Type} (Δ : Env J) (π : J → I), Link Γ Δ π →
      Quick Δ (fun j => F (π j)) →
      Stored Δ (fun j => A (π j)) (fun j => a (π j)) (fun j => b (π j))) :
    Stored Γ A a b :=
  let t := h _ _ (Link.extend (Γ:=Γ) p.bounded) (Ext.last p.bounded)
  ⟨p.letIn t.work,t.count⟩

theorem Stored.get (u : Stored Γ A a b) (p : Link Γ Δ π) :
    Stored Δ (fun j => A (π j)) (fun j => a (π j)) (fun j => b (π j)) :=
  ⟨p.lift u.work,Soft.reindex p u.count⟩

variable [Store X] [Store Y] {P : X → Y → Prop} {u : X → Nat} {v : Y → Nat}
  {L : I → List X} {R : I → List Y}

theorem Stored.pack (D : Covering X Y P) (k : Fast u) (h : Fast v)
    (l : Makes Γ L a) (r : Makes Γ R a) (p : Soft Γ (fun i => (L i).length) b)
    (q : Soft Γ (fun i => (R i).length) b) (z : Soft Γ b a) :
    Stored Γ (fun i => block D u v (L i) (R i)) a b := by
  apply Stored.stage (l.pair r)
  intro J Δ π w t
  have e := Hub.pack D (a:=fun j => b (π j)) (u:=u) (v:=v) @k @h t.first t.second
    (Soft.reindex w p) (Soft.reindex w q)
  exact ⟨e.work.slow (Soft.reindex w z),e.count⟩

end Reach.Hub
