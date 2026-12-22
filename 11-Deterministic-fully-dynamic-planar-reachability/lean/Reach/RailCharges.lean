module
public import Reach.RailMemory

@[expose] public section

/-! Read all children and charge the complete ordinary search network against the local width allowance. -/
namespace Reach.Rails
open Alg Bracket
noncomputable section
variable {S : Foil.Sheet} {T : Foil.Tags} {k i m n R h a b : Nat} {f : Flux.Signal Nat}
open Word
variable {I J K : Type} {Γ : Env I} {Δ : Env J} {Ω : Env K} {π : J → I}
  {S : I → Foil.Sheet} {T : I → Foil.Tags} {B C L : I → List Nat}
  {x y z i j k n m a b h R : I → Nat} {f g : I → Flux.Signal Nat}

structure OpenJob (Γ : Env I) (S : I → Foil.Sheet) (T : I → Foil.Tags)
    (R a b k i : I → Nat) (B : I → List Nat) : Prop extends Station Γ S T R k i where
  legal : ∀ x, Legal (S x) (T x) (B x)
  light : ∀ x, Rails.light (S x) (T x) (B x) (a x) (b x) (k x) (i x)
  real : ∀ x, 0 < b x
  pins : bounded Γ.size B

def Supplied (Γ : Env I) (S : I → Foil.Sheet) (T : I → Foil.Tags) (R k i : I → Nat)
    (f : I → Flux.Signal Nat) (B : I → List Nat) :=
  ∀ {J : Type} (Δ : Env J) (π : J → I) (x : J → Nat), Link Γ Δ π →
    (∀ j, x j ∈ children (S (π j)) (T (π j)) (k (π j)) (i (π j))) →
    Quick Δ x →
    Station Δ (fun j => S (π j)) (fun j => T (π j)) (fun j => R (π j))
      (fun j => k (π j)-1) x ∧
    Quick Δ (fun j => full (S (π j)) (T (π j)) (f (π j)) (B (π j)) (k (π j)-1) (x j))

theorem Supplied.read (t : Supplied Γ S T R k i f B) :
    Resident Γ S T R k i f := by
  intro J Δ π x p l v
  have h := t _ _ _ p l v
  exact ⟨h.1,h.2.first.congr (fun _ => projection ..)⟩

namespace OpenJob
variable (q : OpenJob Γ S T R a b k i B)
include q

theorem covers (x : I) : Allow (S x) (T x) (k x) (i x) (width (a x) (R x)) :=
  (q.good x).light_allow (q.light x) (q.live x)

theorem card :
    Soft Γ (fun x => (record (S x) (T x) (k x) (i x)).2.1.length)
      (fun x => line (a x) (R x) (b x)) :=
  ((tinyConst _ 12).times _).weaken (by intro x; have := (q.covers x).cards; simp only [line]; omega)

variable (t : Supplied Γ S T R k i f B)
include t

theorem entry_refs : Few Γ (fun x =>
    gathered (S x) (T x) (k x) (i x) (full (S x) (T x) (f x) (B x) (k x-1))) :=
  q.toStation.few.map (m:=fun x => full (S x) (T x) (f x) (B x) (k x-1))
    (fun _ _ _ p l v => (t _ _ _ p l v).2)

theorem spent : Soft Γ (fun x => Relay.cost (active (S x) (T x) (f x) (k x) (i x))
    (gathered (S x) (T x) (k x) (i x) (full (S x) (T x) (f x) (B x) (k x-1))))
    (fun x => line (a x) (R x) (b x)) := by
  have z : Soft Γ (fun x => tally
      (fun n => Relay.weight (full (S x) (T x) (f x) (B x) (k x-1) n))
      (children (S x) (T x) (k x) (i x))) (fun x => line (a x) (R x) (b x)) := by
    apply Soft.few q.toStation.few
    intro J Δ π x p l v
    have s := (t _ _ _ p l v).1
    have h j := (q.good _).light_child (q.legal _) (l j) (q.light _)
    exact (s.count (fun j => f (π j)) (p.small q.pins) (b:=fun j => b (π j))
      (fun j => promoted (h j) (q.real _))).boost
        (fun j => Nat.add_le_add_right ((q.covers _).subs _ (l j)) _)
  apply (q.card.plus z).weaken
  intro x
  simp only [Relay.cost,gathered,tally,List.map_map,List.length_map,Function.comp_def,
    active,Weld.issued]
  exact Nat.add_le_add_right (List.length_filter_le ..) _
end OpenJob

end
end Reach.Rails
