module
public import Reach.RailInterface

@[expose] public section

/-! Emission and filtering of every cross-region arc. The estimate applies also when every direction is disabled. -/
namespace Reach.Rails
open Alg Bracket
noncomputable section
variable {S : Foil.Sheet} {T : Foil.Tags} {k i m n R h a b : Nat} {f : Flux.Signal Nat}
open Word
variable {I J K : Type} {Γ : Env I} {Δ : Env J} {Ω : Env K} {π : J → I}
  {S : I → Foil.Sheet} {T : I → Foil.Tags} {B C L : I → List Nat}
  {x y z i j k n m a b h R : I → Nat} {f g : I → Flux.Signal Nat}
variable {P : I → List Nat} {D : I → Bank} {Z : I → Overlay}

theorem fast_crossingCard {v : I → Foil.Row} (q : Quick Γ v) :
    Quick Γ (fun x => crossingCard (v x)) :=
  ((constant _ 2).code q.first).pair
    ((fast_tip q.first).pair ((fast_tip q.second.first).pair (flag _ false)))

namespace Listed
variable (q : Listed Γ S T R a b h B)
include q

theorem crossing_length :
    Soft Γ (fun x => (crossings (S x) (T x) (a x) (b x) (h x) (B x)).length)
      (fun x => queryCost (S x) (R x) (a x) (b x) (B x)) :=
  q.overall.weaken (fun _ => cross_cost ..)

theorem cards :
    Makes Γ (fun x => (crossings (S x) (T x) (a x) (b x) (h x) (B x)).map crossingCard)
      (fun x => queryCost (S x) (R x) (a x) (b x) (B x)) := by
  apply q.rows.join
  intro J Δ π p t
  exact (t.map (m:=fun _ => crossingCard) (fun _ _ _ _ _ x => fast_crossingCard x)).slow
    (Soft.reindex p q.crossing_length)

theorem issue (v : Access Γ f) :
    Makes Γ (fun x => connectors (f x) (S x) (T x) (a x) (b x) (h x) (B x))
      (fun x => queryCost (S x) (R x) (a x) (b x) (B x)) := by
  apply q.cards.join
  intro J Δ π p t
  exact (Weld.make_issued t (v.get p)).slow ((Soft.reindex p q.crossing_length).weaken
    (by intro; simp))

theorem cost (s : ∀ x, Correct (S x) (T x) (f x) (B x) (a x) (b x) (h x+1) (D x) (Z x)) :
    Soft Γ (fun x => Relay.cost (connectors (f x) (S x) (T x) (a x) (b x) (h x) (B x))
      (fetched (D x) (Z x) (S x) (T x) (a x) (b x) (h x) (B x)))
      (fun x => queryCost (S x) (R x) (a x) (b x) (B x)) := by
  apply Soft.plus _ (q.weight_sum s)
  exact q.crossing_length.weaken (by
    intro; rw [connectors,Weld.issued,List.length_map]
    exact Nat.le_trans (List.length_filter_le ..) (Nat.le_of_eq (List.length_map _)))

theorem extract (d : Quick Γ D) (w : Quick Γ Z) (v : Access Γ f)
    (s : ∀ x, Correct (S x) (T x) (f x) (B x) (a x) (b x) (h x+1) (D x) (Z x))
    (bound : bounded Γ.size (fun x => queryCost (S x) (R x) (a x) (b x) (B x))) :
    Makes Γ (fun x => exposedGraph (D x) (Z x) (f x) (S x) (T x) (a x) (b x) (h x) (B x))
      (fun x => queryCost (S x) (R x) (a x) (b x) (B x)) := by
  apply ((q.issue v).pair (q.read_list d w)).join
  intro J Δ π p t
  exact (Relay.make_network t.first t.second ((p.small (q.length.bound bound)).le
    (by intro; simp [fetched]))).slow (Soft.reindex p (q.cost s))

theorem output (s : ∀ x, Correct (S x) (T x) (f x) (B x) (a x) (b x) (h x+1) (D x) (Z x)) :
    Soft Γ (fun x => (exposedGraph (D x) (Z x) (f x) (S x) (T x) (a x) (b x) (h x) (B x)).length)
      (fun x => queryCost (S x) (R x) (a x) (b x) (B x)) :=
  ((q.cost s).scale 2).weaken (fun _ => Relay.net_size ..)
end Listed

end
end Reach.Rails
