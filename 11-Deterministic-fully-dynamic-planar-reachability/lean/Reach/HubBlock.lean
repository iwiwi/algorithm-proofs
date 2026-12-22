module
public import Reach.HubBuild

@[expose] public section

/-! A binary relation given by an intersection index realizes a block of arcs, with two independent endpoint maps. -/
namespace Reach.Hub
open Alg Word
variable {I J K X Y Z : Type} {Γ : Env I} {Δ : Env J} {π : J → I}
  {n i j x y z k : Nat}

variable [Store X] [Store Y] {P : X → Y → Prop} {u : X → Nat} {v : Y → Nat}
  {A : I → List X} {B : I → List Y} {a : I → Nat}

def side (u : X → Nat) (f : X → List Nat) (x : X) := (f x).map (fun j => (u x,j))

theorem side_sparse {f : X → List Nat} (k : Fast u) (h : Sparse f) :
    Sparse (side u f) := by
  intro I Γ x q
  exact (h q).map (m:=fun i j => (u (x i),j)) (fun _ _ _ p _ r => (p.get (k q)).pair r)

def block (D : Covering X Y P) (u : X → Nat) (v : Y → Nat) (L : List X) (R : List Y) : Wiring :=
  (L.flatMap (side u D.left),R.flatMap (side v D.right))

omit [Store X] in
theorem side_iff {f : X → List Nat} {L : List X} :
    (x,i) ∈ L.flatMap (side u f) ↔ ∃ z ∈ L, u z = x ∧ i ∈ f z := by
  simp [side]; grind

theorem link_block (D : Covering X Y P) (u : X → Nat) (v : Y → Nat) (L : List X) (R : List Y) :
    link (block D u v L R) x y ↔ ∃ l ∈ L, ∃ r ∈ R, u l = x ∧ v r = y ∧ P l r := by
  simp only [link,block,side_iff,D.ok]
  constructor
  · rintro ⟨i,⟨l,p,h,q⟩,r,t,k,w⟩
    exact ⟨l,p,r,t,h,k,i,q,w⟩
  rintro ⟨l,p,r,t,h,k,i,q,w⟩
  exact ⟨i,⟨l,p,h,q⟩,r,t,k,w⟩

theorem pack (D : Covering X Y P) (k : Fast u) (h : Fast v)
    (l : Quick Γ A) (r : Quick Γ B) (p : Soft Γ (fun i => (A i).length) a)
    (q : Soft Γ (fun i => (B i).length) a) :
    Built Γ (fun i => block D u v (A i) (B i)) a := by
  have left : Sparse (side u D.left) := fun w => side_sparse (u:=u) @k D.fastL w
  have right : Sparse (side v D.right) := fun w => side_sparse (u:=v) @h D.fastR w
  exact ⟨((Sparse.linear @left l).slow p).pair ((Sparse.linear @right r).slow q),
    ((Sparse.size @left l).chain p).plus ((Sparse.size @right r).chain q)⟩

end Reach.Hub
