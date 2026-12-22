module
public import Reach.WeldBoundary

@[expose] public section

/-! Assembling the signed input for any number of subregions. Auxiliary nodes are private to the assembly. -/
namespace Reach.Weld
open Alg Signs Sweeps Contours Flux Tape
variable {E F X : Type} {p : Ends Nat E} {d : Ends F E} {r : Dart E → Dart E}
  {u : E → Nat} {j : Dart E → Nat} {L : List E} {i : F → F}
  {a b : Signal Nat} {k K z y : Signal E} {D : PredV (Dart E)}
  {f : Nat → Bool} {v : Bool} {S P : Bay.Sheet} {W M : Mesh} {l : List Arc}
  {H G : Net Nat} {x w : Sheet Nat} {T U : PredV Nat} {A : X → Signal Nat}

variable {R : X → Mesh} {M : List Mesh}

def Even (a : Signal Nat) := ∀ x, a x = true → Sockets.real x

theorem supply (t : Partition a A) (q : Even a)
    (m : graph l = links p a A D z) (n : ∀ W, W ∈ M ↔ ∃ i, R i = W)
    (h : ∀ i, Holds (main p (A i) D z) (front p (A i)) (R i)) :
    Cert (main p a D z) (graph (Sockets.assemble l M))
      (fun x => exposed p A x ∧ Sockets.real x) := by
  have b := bundles (B:=fun i => openSet (A i)) (meet_links p a A D z)
    (symmetric _ _ _ _) (fun i => supported p (A i) D z)
    (fun i => net_supported (h i)) t.apart
    (fun i => (h i).enlarge (supported _ _ _ _) (fun _ u d => d i u))
  rw [t.decompose,←m,joined n] at b
  have g : Sockets.Pure (Sockets.union l M) := by
    rw [←joined n,m]
    exact pure ((supported p a (spare p a A D) z).sub q)
      (fun i => (net_supported (h i)).sub (fun x e => q x (t.mono i x e)))
  have u := Sockets.supply (b.restrict (U:=fun x => exposed p A x ∧ Sockets.real x)
    (fun _ e => e.1)) g (fun _ s => s.2)
  exact u

end Reach.Weld
