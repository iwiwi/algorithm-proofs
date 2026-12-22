module
public import Reach.RailVisit

@[expose] public section

/-! Each implementation step reads the already repaired lower levels. The number of candidate patches, tests, writes and keys is charged. -/
namespace Reach.Rails
open Alg Bracket
noncomputable section
variable {S : Foil.Sheet} {T : Foil.Tags} {k i m n R h a b : Nat} {f : Flux.Signal Nat}
open Word
variable {I J K : Type} {Γ : Env I} {Δ : Env J} {Ω : Env K} {π : J → I}
  {S : I → Foil.Sheet} {T : I → Foil.Tags} {B C L : I → List Nat}
  {x y z i j k n m a b h R : I → Nat} {f g : I → Flux.Signal Nat}
variable {P : I → List Nat} {D : I → Bank} {Z : I → Overlay}

namespace Repair
variable (q : Repair Γ S T R a b h B P f) (t : Quick Γ k) (l : ∀ x, k x ≤ h x)
    (d : Quick Γ D) (w : Quick Γ Z)
    (r : ∀ x, Correct (S x) (T x) (f x) (B x) (a x) (b x) (k x) (D x) (Z x))
include q t l d w r

theorem children_ready (o : OpenJob Γ S T R a b k i B) :
    Supplied Γ S T R k i f B := by
  intro J Δ π x p m y
  have s := (q.toCache.get p).child_at (p.get t) (fun _ => l _) y m
  exact ⟨s,read_full (p.get d) (p.get w) ((p.get t).sub (constant _ 1)) y
    (fun _ => r _) (fun j => child_lt (m j)) s.live
    (fun j => (q.good _).light_child (q.used _) (m j) (o.light _))⟩

theorem write_one (v : Quick Γ i)
    (m : ∀ x, i x ∈ targets (S x) (T x) (B x) (P x) (a x) (b x) (k x)) :
    Makes Γ (fun x => stamp (S x) (T x) (f x) (B x) (k x) (i x))
      (fun x => effort (a x) (R x) (b x) (B x)) := by
  apply ((t.code v).cost _).pair
  apply ((q.toCache.home_list t l q.homes v).relax
    (b:=fun x => effort (a x) (R x) (b x) (B x)) (fun _ => Nat.le_add_left ..)).join
  intro J Δ π p y
  have g := q.get p
  have a' := g.open_at (p.get t) (fun _ => l _) (p.get v) (fun _ => m _)
  exact (a'.run (fun _ _ _ => g.children_ready (p.get t) (fun _ => l _) (p.get d)
    (p.get w) (fun _ => r _) a' _ _ _) (fun _ _ _ => g.directions _ _ _) y).relax
    (fun _ => Nat.le_add_right ..)

theorem write_batch :
    Makes Γ (fun x => batchAt (S x) (T x) (f x) (B x) (P x) (a x) (b x) (k x))
      (fun x => effort (a x) (R x) (b x) (B x)) := by
  apply ((q.select t l).relax (b:=fun x => effort (a x) (R x) (b x) (B x))
    (fun _ => Nat.le_add_left ..)).join
  intro J Δ π p y
  apply (Few.mk y (Soft.reindex p (q.count k))).thread
  intro K Ω ρ x z m v
  have u := p.compose z
  exact (q.get u).write_one (u.get t) (fun _ => l _) (u.get d) (u.get w)
    (fun _ => r _) v m

theorem apply_batch :
    Makes Γ (fun x => (batchAt (S x) (T x) (f x) (B x) (P x) (a x) (b x) (k x)).foldl
      Tree.save (Z x)) (fun x => effort (a x) (R x) (b x) (B x)) := by
  apply (q.write_batch t l d w r).join
  intro J Δ π p y
  have u : TinyCost Δ (fun j => (batchAt (S (π j)) (T (π j)) (f (π j)) (B (π j))
      (P (π j)) (a (π j)) (b (π j)) (k (π j))).length) :=
    by simp only [batchAt,List.length_map]; exact Soft.reindex p (q.count k)
  exact ((y.foldCopy (p.get w) Tree.copies_save (fun _ _ _ a b => a.save b)).fast u).cost _
end Repair

end
end Reach.Rails
