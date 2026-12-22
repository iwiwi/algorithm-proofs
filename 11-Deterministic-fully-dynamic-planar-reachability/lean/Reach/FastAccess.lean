module
public import Reach.ListVector

@[expose] public section

/-! Uniform table access in any extended working environment. All construction costs remain separate. -/
namespace Reach.Alg
open Word
variable {I J K X Y Z : Type} {n c d i j k l x y z t : Nat}
variable {Γ : Env I} {Δ : Env J} {Ω : Env K}
variable [Store X] [Store Y] [Store Z] {f : I → X} {g : I → Y} {r : I → Z}
  {a b m : I → Nat}

def Access (Γ : Env I) (t : I → X → Y) :=
  ∀ {J : Type} (Δ : Env J) (π : J → I) (x : J → X), Link Γ Δ π →
    Quick Δ x → Quick Δ (fun j => t (π j) (x j))

variable {t : I → X → Y} {s : I → Y → Z}

theorem Access.atArg (h : Access Γ t) (q : Quick Γ f) :
    Quick Γ (fun i => t i (f i)) := h _ _ _ (Link.same _) q

theorem Access.get (h : Access Γ t) (p : Link Γ Δ π) :
    Access Δ (fun j => t (π j)) :=
  fun _ _ _ u => h _ _ _ (p.compose u)

theorem Access.after (h : Access Γ s) (p : Access Γ t) :
    Access Γ (fun i x => s i (t i x)) :=
  fun _ _ _ u q => h _ _ _ u (p _ _ _ u q)

theorem Access.congr {u : I → X → Y} (h : Access Γ t) (e : ∀ i, t i = u i) :
    Access Γ u := (funext e) ▸ h

theorem accesses {A : I → Tree X} (q : Quick Γ A) :
    Access Γ (fun i => (A i).get) :=
  fun _ _ _ p => (p.get q).get

theorem point_access {l : I → List Nat} (q : Quick Γ (fun i => vector (l i))) :
    Access Γ (fun i => Same.point (l i)) :=
  fun _ _ _ p => read_point (p.get q)

theorem Quick.applyEach {l : I → List X} (q : Quick Γ l) (h : Access Γ t) :
    Makes Γ (fun i => (l i).map (t i)) (fun i => (l i).length) :=
  q.map (fun _ _ _ p _ z => h _ _ _ p z)

end Reach.Alg
