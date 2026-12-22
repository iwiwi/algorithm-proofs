module
public import Reach.WorkFilter

@[expose] public section

/-! An update supplies at most a short list of port changes and the new edit journal. Each candidate is tested before a merge is run. -/
namespace Reach.Rails
open Alg Bracket
noncomputable section
variable {S : Foil.Sheet} {T : Foil.Tags} {k i m n R h a b : Nat} {f : Flux.Signal Nat}
open Word
variable {I J K : Type} {Γ : Env I} {Δ : Env J} {Ω : Env K} {π : J → I}
  {S : I → Foil.Sheet} {T : I → Foil.Tags} {B C L : I → List Nat}
  {x y z i j k n m a b h R : I → Nat} {f g : I → Flux.Signal Nat}
variable {P : I → List Nat} {D : I → Bank} {Z : I → Overlay}

structure Repair (Γ : Env I) (S : I → Foil.Sheet) (T : I → Foil.Tags) (R a b h : I → Nat)
    (B P : I → List Nat) (f : I → Flux.Signal Nat) : Prop extends Cache Γ S T R a h where
  qa : Quick Γ a
  qb : Quick Γ b
  pos : ∀ x, 0 < b x
  homes : Quick Γ B
  boundedList : bounded Γ.size (fun x => (B x).length)
  few : Few Γ P
  directions : Access Γ f
  used : ∀ x, Legal (S x) (T x) (B x)
  live : ∀ x, Legal (S x) (T x) (P x)

def effort (a R b : Nat) (B : List Nat) := tariff a R b + B.length

namespace Repair
variable (q : Repair Γ S T R a b h B P f)
include q

theorem get (p : Link Γ Δ π) :
    Repair Δ (fun j => S (π j)) (fun j => T (π j)) (fun j => R (π j)) (fun j => a (π j))
      (fun j => b (π j)) (fun j => h (π j)) (fun j => B (π j)) (fun j => P (π j))
      (fun j => f (π j)) :=
  ⟨q.toCache.get p,p.get q.qa,p.get q.qb,fun _ => q.pos _,p.get q.homes,
    p.small q.boundedList,q.few.get p,fun _ _ _ t => q.directions _ _ _ (p.compose t),fun _ => q.used _,fun _ => q.live _⟩

theorem select (t : Quick Γ k) (l : ∀ x, k x ≤ h x) :
    Makes Γ (fun x => targets (S x) (T x) (B x) (P x) (a x) (b x) (k x))
      (fun x => (B x).length) := by
  apply (q.toCache.find t l q.few).filterWork
  intro J Δ π x p m v
  have d := q.get p
  exact d.toCache.check_light (p.get t) (fun _ => l _) d.homes v d.qa d.qb d.boundedList
    (fun j => (d.good j).impact_live (d.live j) (m j))

theorem count (k : I → Nat) :
    TinyCost Γ (fun x => (targets (S x) (T x) (B x) (P x) (a x) (b x) (k x)).length) := by
  apply q.few.count.ofLe
  intro x
  exact Nat.le_trans (List.length_filter_le ..) (Nat.le_of_eq (List.length_map _))

theorem open_at (t : Quick Γ k) (l : ∀ x, k x ≤ h x) (v : Quick Γ i)
    (m : ∀ x, i x ∈ targets (S x) (T x) (B x) (P x) (a x) (b x) (k x)) :
    OpenJob Γ S T R a b k i B :=
  ⟨q.toCache.station t l v
    (fun x => (q.good x).impact_live (q.live x) (selected.mp (m x)).1),
    q.used,fun x => (selected.mp (m x)).2,q.pos,q.homes.bound⟩
end Repair

end
end Reach.Rails
