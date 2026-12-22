module
public import Reach.RailCensus

@[expose] public section

/-! Materialize the list of candidate keys in a level without iterating over the entire partition. -/
namespace Reach.Rails
open Alg Bracket
noncomputable section
variable {S : Foil.Sheet} {T : Foil.Tags} {k i m n R h a b : Nat} {f : Flux.Signal Nat}
open Word
variable {I J K : Type} {Γ : Env I} {Δ : Env J} {Ω : Env K} {π : J → I}
  {S : I → Foil.Sheet} {T : I → Foil.Tags} {B C L : I → List Nat}
  {x y z i j k n m a b h R : I → Nat} {f g : I → Flux.Signal Nat}

def planCost (S R a b B) := countCap S R a b B + List.length B

theorem large_cost {S T R k a b B} (q : Ready S T R) :
    (large S T a k).length + (crowded S T k B b).length ≤ planCost S R a b B := by
  have z := Nat.add_le_add (q.large_le a k) (crowd_limit S T k B b)
  exact Nat.le_trans z (show limit S R a b B ≤ _ by unfold planCost countCap; omega)

structure Survey (Γ : Env I) (S : I → Foil.Sheet) (T : I → Foil.Tags)
    (R a b h : I → Nat) (B : I → List Nat) : Prop extends Cache Γ S T R a h where
  qa : Quick Γ a
  qb : Quick Γ b
  qh : Quick Γ h
  pins : Quick Γ B
  short : bounded Γ.size (fun x => (B x).length)
  legal : ∀ x, Legal (S x) (T x) (B x)
  top : ∀ x, (ids (S x) (T x) (h x)).length ≤ 1

namespace Survey
variable (q : Survey Γ S T R a b h B)
include q

theorem get (p : Link Γ Δ π) :
    Survey Δ (fun j => S (π j)) (fun j => T (π j)) (fun j => R (π j)) (fun j => a (π j))
      (fun j => b (π j)) (fun j => h (π j)) (fun j => B (π j)) :=
  ⟨q.toCache.get p,p.get q.qa,p.get q.qb,p.get q.qh,p.get q.pins,p.small q.short,
    fun _ => q.legal _,fun _ => q.top _⟩

theorem find_heavy (t : Quick Γ k) (l : ∀ x, k x ≤ h x) :
    Makes Γ (fun x => heavy (S x) (T x) (a x) (b x) (k x) (B x))
      (fun x => planCost (S x) (R x) (a x) (b x) (B x)) := by
  let cost i := planCost (S i) (R i) (a i) (b i) (B i)
  have z x := large_cost (k:=k x) (a:=a x) (b:=b x) (B:=B x) (q.good x)
  have w := Hub.combine ((q.toCache.large_at t l).cost cost)
    ((q.toCache.crowded_at t l q.pins q.short q.qb).relax (fun _ => Nat.le_add_left ..))
    (Soft.point (fun i => Nat.le_succ_of_le (Nat.le_trans (Nat.le_add_right ..) (z i))))
  apply w.join
  intro J Δ π p u
  exact (fast_unique u).relax (by intro j; rw [List.length_append]; exact z _)

theorem expand (t : Quick Γ k) (l : ∀ x, k x ≤ h x) :
    Makes Γ (fun x => candidates (S x) (T x) (a x) (b x) (h x) (B x) (k x))
      (fun x => planCost (S x) (R x) (a x) (b x) (B x)) := by
  apply (t.eqNat q.qh).test
  · exact ((q.toCache.ids_at t l).on _).congr (g:=fun x =>
      candidates (S x.val) (T x.val) (a x.val) (b x.val) (h x.val) (B x.val) (k x.val))
      (by intro i; rw [candidates,ite_eq_left (of_decide_eq_true i.property)]) |>.cost _
  have p := Link.under Γ (fun x => decide (k x = h x) = false)
  have d (i : {i // decide (k i = h i)=false}) : k i.val + 1 ≤ h i.val :=
    Nat.lt_of_le_of_ne (l i.val) (of_decide_eq_false i.property)
  apply ((q.get p).find_heavy (p.get t.succ) d).join
  intro J Δ π w u
  let ρ (j : J) := (π j).val
  let cost j := planCost (S (ρ j)) (R (ρ j)) (a (ρ j)) (b (ρ j)) (B (ρ j))
  have e j : (heavy (S (ρ j)) (T (ρ j)) (a (ρ j)) (b (ρ j)) (k (ρ j)+1) (B (ρ j))).length ≤ cost j :=
    Nat.le_trans ((q.good _).heavy_le ..) (by unfold cost planCost countCap; omega)
  apply ((u.flatThin (op:=fun j => children (S (ρ j)) (T (ρ j)) (k (ρ j)+1)) ?_).relax e).join
  · intro K Ω σ r g
    apply ((fast_unique g).slow (size_soft 2 ?_)).congr
    · intro i; rw [candidates,ite_eq_right (of_decide_eq_false (π (σ i)).property)]
    intro i
    exact Nat.le_trans (Contours.flat_bound _ _ 2 (fun _ m =>
      (q.good _).small (((q.good _).heavy_iff (q.legal _) _).mp m).1))
      (Nat.mul_le_mul_left _ (e _))
  intro K Ω σ x r m v
  have a' := (p.compose w).compose r
  exact ((q.toCache.get a').station (a'.get t.succ) (fun _ => d _) v
    (fun i => ((q.good _).heavy_iff (q.legal _) _ |>.mp (m i)).1)).few
end Survey

end
end Reach.Rails
