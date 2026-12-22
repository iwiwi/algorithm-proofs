module
public import Reach.RailBatch

@[expose] public section

/-! All archive writes for a transition. Earlier levels are already current when needed as signed or ordinary inputs. -/
namespace Reach.Rails
open Alg Bracket
noncomputable section
variable {S : Foil.Sheet} {T : Foil.Tags} {k i m n R h a b : Nat} {f : Flux.Signal Nat}
open Word
variable {I J K : Type} {Γ : Env I} {Δ : Env J} {Ω : Env K} {π : J → I}
  {S : I → Foil.Sheet} {T : I → Foil.Tags} {B C L : I → List Nat}
  {x y z i j k n m a b h R : I → Nat} {f g : I → Flux.Signal Nat}
variable {P : I → List Nat} {D : I → Bank} {Z : I → Overlay}

theorem Repair.advance (q : Repair Γ S T R a b h C P g) (d : Quick Γ D) (w : Quick Γ Z)
    (u : Quick Γ h) (j : TinyCost Γ h)
    (old : ∀ x, Correct (S x) (T x) (f x) (B x) (a x) (b x) (h x+1) (D x) (Z x))
    (held : ∀ x, Retains (S x) (T x) (h x) (B x) (Z x))
    (change : ∀ x, Change (S x) (T x) (f x) (g x) (B x) (C x) (P x)) :
    Makes Γ (fun x => fixUp (S x) (T x) (g x) (C x) (P x) (a x) (b x) (h x+1) (Z x))
      (fun x => effort (a x) (R x) (b x) (C x)) := by
  let val x k := fixUp (S x) (T x) (g x) (C x) (P x) (a x) (b x) k (Z x)
  have t := j.sum (tinyConst _ 1)
  apply rounds (val:=val) u.succ t _ w
  · intro J Δ π k p l v y
    have b : ∀ i, k i ≤ h (π i) := fun i => Nat.le_of_lt_succ (l i)
    have z := q.get p
    apply (z.apply_batch v b (p.get d) y (fun i => ((old _).less (Nat.le_of_lt (l i))).advance
      (q.good _) (change _))).congr
    exact fun _ => (one_more ..).symm
  let U := {z : I × Nat // z.2 ≤ h z.1 + 1}
  let π : U → I := fun z => z.val.1
  have t : Link Γ (Γ.atMap π) π := ⟨fun _ => rfl,identity _⟩
  exact (q.toCache.get t).retained (t.small u.bound) (t.small q.homes.bound) (Z:=fun i : U =>
    val (π i) i.val.2) (fun i =>
      ((held _).more (change _).sub).extend (q.good _) (q.live _) i.property _ _ _)

end
end Reach.Rails
