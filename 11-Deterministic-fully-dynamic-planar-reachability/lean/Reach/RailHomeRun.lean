module
public import Reach.RailStorage

@[expose] public section

/-! Update selection and home enumeration by scans of the live journal and actual numerical identifiers. -/
namespace Reach.Rails
open Alg Bracket
noncomputable section
variable {S : Foil.Sheet} {T : Foil.Tags} {k i m n R h a b : Nat} {f : Flux.Signal Nat}
open Word
variable {I J K : Type} {Γ : Env I} {Δ : Env J} {Ω : Env K} {π : J → I}
  {S : I → Foil.Sheet} {T : I → Foil.Tags} {B C L : I → List Nat}
  {x y z i j k n m a b h R : I → Nat} {f g : I → Flux.Signal Nat}

namespace Cache
variable (q : Cache Γ S T R a h) (t : Quick Γ k) (l : ∀ x, k x ≤ h x)
include q t l

theorem member_list (v : Quick Γ B) (z : Quick Γ i) :
    Makes Γ (fun x => members (S x) (T x) (k x) (i x) (B x))
      (fun x => (B x).length) :=
  v.filter (m:=fun x => belongs (S x) (T x) (k x) (i x))
    (fun _ _ _ p _ u => ((q.get p).group_at (p.get t) (fun _ => l _) u).eqNat (p.get z))

theorem hit_count (v : Quick Γ B) (z : Quick Γ i)
    (s : bounded Γ.size (fun x => (B x).length)) :
    Makes Γ (fun x => hits (S x) (T x) (k x) (i x) (B x)) (fun x => (B x).length) := by
  apply (q.member_list t l v z).join
  intro J Δ π p w
  exact (w.length ((p.small s).le (fun _ => List.length_filter_le ..))).relax
    (fun _ => List.length_filter_le ..)

theorem home_list (v : Quick Γ B) (z : Quick Γ i) :
    Makes Γ (fun x => homes (S x) (T x) (k x) (i x) (B x)) (fun x => (B x).length) := by
  apply (q.member_list t l v z).join
  intro J Δ π p w
  apply ((fast_unique w).relax (b:=fun j => (B (π j)).length)
    (fun _ => List.length_filter_le ..)).join
  intro K Ω ρ r d
  exact (d.map (m:=fun _ => center) (fun _ _ _ _ _ z => fast_center z)).relax
    (fun _ => Nat.le_trans (unique_le _) (List.length_filter_le ..))

theorem check_light (v : Quick Γ B) (z : Quick Γ i) (w : Quick Γ a) (y : Quick Γ b)
    (s : bounded Γ.size (fun x => (B x).length)) (m : ∀ x, present (S x) (T x) (k x) (i x)) :
    Makes Γ (fun x => test (S x) (T x) (B x) (a x) (b x) (k x) (i x))
      (fun x => (B x).length) := by
  have f := ((q.counts t l z m).second.le w).pair (t.eqNat (constant Γ 0))
  apply (q.hit_count t l v z s).join
  intro J Δ π p d
  exact ((p.get f.first).both ((p.get f.second).orElse (d.le (p.get y)))).cost _

theorem find (v : Few Γ L) :
    Few Γ (fun x => impact (S x) (T x) (k x) (L x)) :=
  v.map (m:=fun x => atId (here (S x) (T x) (k x)))
    (fun _ _ _ p _ u => (q.get p).group_at (p.get t) (fun _ => l _) u)
end Cache

end
end Reach.Rails
