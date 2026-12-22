module
public import Reach.RailExpand

@[expose] public section

/-! Filtering and listing the frontier with one frequency computation per level, including the top level. -/
namespace Reach.Rails
open Alg Bracket
noncomputable section
variable {S : Foil.Sheet} {T : Foil.Tags} {k i m n R h a b : Nat} {f : Flux.Signal Nat}
open Word
variable {I J K : Type} {Γ : Env I} {Δ : Env J} {Ω : Env K} {π : J → I}
  {S : I → Foil.Sheet} {T : I → Foil.Tags} {B C L : I → List Nat}
  {x y z i j k n m a b h R : I → Nat} {f g : I → Flux.Signal Nat}

namespace Survey
variable (q : Survey Γ S T R a b h B)
include q

theorem plan_bound (k : I → Nat) (x : I) :
    (candidates (S x) (T x) (a x) (b x) (h x) (B x) (k x)).length ≤
      planCost (S x) (R x) (a x) (b x) (B x) :=
  Nat.le_trans ((q.good x).top_candidates (q.legal x) (q.top x) ..) (Nat.le_add_right ..)

theorem front_size (k : I → Nat) (x : I) :
    (front (S x) (T x) (a x) (b x) (h x) (B x) (k x)).length ≤
      planCost (S x) (R x) (a x) (b x) (B x) :=
  Nat.le_trans (List.length_filter_le ..) (q.plan_bound k x)

theorem filtering (t : Quick Γ k) (l : ∀ x, k x ≤ h x) :
    Makes Γ (fun x => front (S x) (T x) (a x) (b x) (h x) (B x) (k x))
      (fun x => planCost (S x) (R x) (a x) (b x) (B x)) := by
  apply ((q.expand t l).pair ((q.toCache.census_of t l q.pins q.short).relax
    (fun _ => Nat.le_add_left ..))).join
  intro J Δ π p w
  apply (w.first.filter (m:=fun j i => test (S (π j)) (T (π j)) (B (π j))
    (a (π j)) (b (π j)) (k (π j)) i) ?_).relax (fun j => q.plan_bound k _)
  intro K Ω ρ x r m y
  have v := p.compose r
  have d := (q.toCache.get v).counts (v.get t) (fun _ => l _) y
    (fun j => (q.good _).comes (m j))
  have e := (r.get w.second).lookup y (constant _ 0)
  exact ((d.second.le (v.get q.qa)).both (((v.get t).eqNat (constant _ 0)).orElse
    (e.le (v.get q.qb)))).congr (by
      intro; simp only [test,lookup_census,←hit_width])

theorem slots (t : Quick Γ k) (l : ∀ x, k x ≤ h x) :
    Makes Γ (fun x => slotsAt (S x) (T x) (a x) (b x) (h x) (B x) (k x))
      (fun x => planCost (S x) (R x) (a x) (b x) (B x)) := by
  apply (q.filtering t l).join
  intro J Δ π p w
  exact (w.map (m:=fun j i => (k (π j),i))
    (fun _ _ _ r _ y => ((p.compose r).get t).pair y)).relax (fun _ => q.front_size k _)

theorem enumeration (d : TinyCost Γ h) :
    Makes Γ (fun x => listAt (S x) (T x) (a x) (b x) (h x) (B x))
      (fun x => planCost (S x) (R x) (a x) (b x) (B x)) := by
  apply ((d.sum (tinyConst _ 1)).range q.qh.succ).collect
  · intro J Δ π x p m w
    exact (q.get p).slots w (fun j => Nat.le_of_lt_succ (List.mem_range.mp (m j)))
  intro i x _
  rw [slotsAt,List.length_map]
  exact q.front_size (fun _ => x) i
end Survey

end
end Reach.Rails
