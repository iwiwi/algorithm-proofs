module
public import Reach.RailDeckRun

@[expose] public section

/-! All read procedures carry their dictionary, key and domain proofs. The static index is reused at every edit. -/
namespace Reach.Rails
open Alg Bracket
noncomputable section
variable {S : Foil.Sheet} {T : Foil.Tags} {k i m n R h a b : Nat} {f : Flux.Signal Nat}
open Word
variable {I J K : Type} {Γ : Env I} {Δ : Env J} {Ω : Env K} {π : J → I}
  {S C R : I → Foil.Sheet} {T : I → Foil.Tags} {t : I → Foil.Row} {b : I → Bool}
  {N M : I → Tree Nat} {x y i n k : I → Nat} {L : I → List Nat}
variable {a b c h R : I → Nat} {f : I → Flux.Signal Nat} {D : I → Tree Plan}
  {w : I → Plan} {t : I → Ref}

structure Cache (Γ : Env I) (S : I → Foil.Sheet) (T : I → Foil.Tags) (R a h : I → Nat) : Prop where
  good : ∀ x, Ready (S x) (T x) (R x)
  data : Quick Γ (fun x => deck (S x) (T x) (a x) (h x))

namespace Cache
variable (q : Cache Γ S T R a h)
include q

theorem get (p : Link Γ Δ π) :
    Cache Δ (fun j => S (π j)) (fun j => T (π j)) (fun j => R (π j))
      (fun j => a (π j)) (fun j => h (π j)) :=
  ⟨fun _ => q.good _,p.get q.data⟩

theorem row (m : Quick Γ k) (u : ∀ x, k x ≤ h x) :
    Quick Γ (fun x => kit (S x) (T x) (a x) (k x)) :=
  (q.data.get m).unwrap (fun x => deck_get _ _ _ (u x))

theorem station (m : Quick Γ k) (u : ∀ x, k x ≤ h x) (v : Quick Γ i)
    (l : ∀ x, present (S x) (T x) (k x) (i x)) :
    Station Γ S T R k i :=
  ⟨q.good,l,(((q.row m u).second.first.get v).unwrap (fun x => at_stage (l x)))⟩

theorem counts (m : Quick Γ k) (u : ∀ x, k x ≤ h x) (v : Quick Γ i)
    (l : ∀ x, present (S x) (T x) (k x) (i x)) :
    Quick Γ (fun x => (fringe (S x) (T x) (k x) (i x),mass (S x) (T x) (k x) (i x))) :=
  ((q.row m u).second.second.first.get v).unwrap (fun x => stats_read (l x))

theorem group_at (m : Quick Γ k) (u : ∀ x, k x ≤ h x) (v : Quick Γ i) :
    Quick Γ (fun x => atId (here (S x) (T x) (k x)) (i x)) :=
  (q.row m u).first.lookup v v

theorem ids_at (m : Quick Γ k) (u : ∀ x, k x ≤ h x) :
    Quick Γ (fun x => ids (S x) (T x) (k x)) := (q.row m u).second.second.second.first

theorem large_at (m : Quick Γ k) (u : ∀ x, k x ≤ h x) :
    Quick Γ (fun x => large (S x) (T x) (a x) (k x)) := (q.row m u).second.second.second.second

theorem child_at (m : Quick Γ k) (u : ∀ x, k x ≤ h x) (v : Quick Γ n)
    (l : ∀ x, n x ∈ children (S x) (T x) (k x) (i x)) :
    Station Γ S T R (fun x => k x-1) n :=
  q.station (m.sub (constant Γ 1)) (fun x => Nat.le_trans (Nat.sub_le ..) (u x)) v
    (fun x => (q.good _).valid (l x))
end Cache

end
end Reach.Rails
