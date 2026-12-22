module
public import Reach.RailOutgoing

@[expose] public section

/-! Fully costed extraction of the graph on promoted home IDs from the phase archive. -/
namespace Reach.Rails
open Alg Bracket
noncomputable section
variable {S : Foil.Sheet} {T : Foil.Tags} {k i m n R h a b : Nat} {f : Flux.Signal Nat}
open Word
variable {I J K : Type} {Γ : Env I} {Δ : Env J} {Ω : Env K} {π : J → I}
  {S : I → Foil.Sheet} {T : I → Foil.Tags} {B C L : I → List Nat}
  {x y z i j k n m a b h R : I → Nat} {f g : I → Flux.Signal Nat}
variable {P : I → List Nat} {D : I → Bank} {Z : I → Overlay}

theorem Survey.expose (q : Survey Γ S T R a b h B) (u : TinyCost Γ h) (p : ∀ x, 0 < b x)
    (d : Quick Γ D) (w : Quick Γ Z) (v : Access Γ f)
    (s : ∀ x, Correct (S x) (T x) (f x) (B x) (a x) (b x) (h x+1) (D x) (Z x))
    (bound : bounded Γ.size (fun x => queryCost (S x) (R x) (a x) (b x) (B x))) :
    Makes Γ (fun x => exposedGraph (D x) (Z x) (f x) (S x) (T x) (a x) (b x) (h x) (B x))
      (fun x => queryCost (S x) (R x) (a x) (b x) (B x)) ∧
    Soft Γ (fun x => (exposedGraph (D x) (Z x) (f x) (S x) (T x) (a x) (b x) (h x) (B x)).length)
      (fun x => queryCost (S x) (R x) (a x) (b x) (B x)) := by
  have y := (q.enumeration u).relax (b:=fun x => queryCost (S x) (R x) (a x) (b x) (B x))
    (fun _ => Nat.le_add_right ..)
  have c : Listed (Γ.ext y.bounded) S T R a b h B :=
    ⟨q.get (Link.extend y.bounded),Ext.last y.bounded,u,p⟩
  exact ⟨y.letIn (c.extract (d.keep _) (w.keep _) (v.get (Link.extend y.bounded)) s bound),
    c.output s⟩

end
end Reach.Rails
