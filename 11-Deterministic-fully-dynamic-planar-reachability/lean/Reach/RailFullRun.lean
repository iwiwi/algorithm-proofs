module
public import Reach.WorkProducts

@[expose] public section

/-! One charged full recomputation from the home list and child entries held at the preceding level. -/
namespace Reach.Rails
open Alg Bracket
noncomputable section
variable {S : Foil.Sheet} {T : Foil.Tags} {k i m n R h a b : Nat} {f : Flux.Signal Nat}
open Word
variable {I J K : Type} {Γ : Env I} {Δ : Env J} {Ω : Env K} {π : J → I}
  {S : I → Foil.Sheet} {T : I → Foil.Tags} {B C L : I → List Nat}
  {x y z i j k n m a b h R : I → Nat} {f g : I → Flux.Signal Nat}

namespace OpenJob
variable (q : OpenJob Γ S T R a b k i B) (t : Supplied Γ S T R k i f B)
include q t

theorem search_graph (u : Access Γ f) :
    Makes Γ (fun x => feed (S x) (T x) (f x) (B x) (k x) (i x))
      (fun x => line (a x) (R x) (b x)) := by
  apply ((Weld.make_issued q.data.second.first u).slow q.card).join
  intro J Δ π p w
  have v := (q.entry_refs t).get p
  exact (Relay.make_network w v.read v.count.word).slow (Soft.reindex p (q.spent t))

theorem work :
    Soft Γ (fun x => Promote.fee (feed (S x) (T x) (f x) (B x) (k x) (i x))
      (homes (S x) (T x) (k x) (i x) (B x)) (Weld.width (page (S x) (T x) (k x) (i x))))
      (fun x => tariff (a x) (R x) (b x)) := by
  let C x := homes (S x) (T x) (k x) (i x) (B x)
  let A x := feed (S x) (T x) (f x) (B x) (k x) (i x)
  let W x := Weld.width (page (S x) (T x) (k x) (i x))
  let U x := line (a x) (R x) (b x)
  have e x : (C x).length ≤ b x := promoted (q.light x) (q.real x)
  have h : Soft Γ (fun x => (A x).length) U :=
    ((q.spent t).scale 2).weaken (fun _ => Relay.net_size ..)
  have l : Soft Γ (fun x => (C x).length) U :=
    Soft.point (fun x => Nat.le_succ_of_le
      (Nat.le_trans (e x) (Nat.le_trans (markup_le _) (Nat.le_add_left ..))))
  have w : Soft Γ W U :=
    Soft.point (fun x => Nat.le_succ_of_le (Nat.le_trans ((q.good x).fit (q.live x))
      (Nat.le_trans (q.covers x).self (Nat.le_add_right ..))))
  have v : Soft Γ (fun x => Promote.sweep (A x) (C x) (W x)+1) U :=
    ((h.plus l).plus w).zero_add.zero_add
  exact (v.product (fun x => markup (b x)+1)).weaken
    (fun x => Nat.mul_le_mul_right _ (Nat.succ_le_succ (sq_le (e x))))

theorem run (u : Access Γ f) (r : Quick Γ (fun x => homes (S x) (T x) (k x) (i x) (B x))) :
    Makes Γ (fun x => full (S x) (T x) (f x) (B x) (k x) (i x))
      (fun x => tariff (a x) (R x) (b x)) := by
  simp only [full_eq]
  apply ((q.toStation.run t.read u q.covers).relax
    (b:=fun x => tariff (a x) (R x) (b x))
    (fun _ => Nat.le_trans (Nat.le_add_right ..) (tariff_le ..))).pair
  apply ((q.search_graph t u).relax (b:=fun x => tariff (a x) (R x) (b x))
    (fun _ => tariff_le ..)).join
  intro J Δ π p w
  exact (Promote.run w (p.get r) (q.toStation.nav.get p)).slow (Soft.reindex p (q.work t))
end OpenJob

end
end Reach.Rails
