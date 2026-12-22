module
public import Reach.RailBank

@[expose] public section

/-! Lookups and the uniform invariant on stored identifiers and junction names. -/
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

theorem quick_null (Γ : Env I) : Quick Γ (fun _ => Rails.empty) := by
  have t := Alg.empty Γ (X:=Nat × Nat)
  exact (t.pair t).pair (t.pair t)

theorem quick_bank {B : I → Bank} (z : Quick Γ B) (u : Quick Γ k) (v : Quick Γ i) :
    Quick Γ (fun x => bankGet (B x) (k x) (i x)) :=
  (z.lookup u (leaf Γ)).lookup v (quick_null Γ)

namespace Cache
variable (q : Cache Γ S T R a h)
include q

theorem bank_words (m : bounded Γ.size n) (b : ∀ x, n x ≤ h x + 1) (f : I → Flux.Signal Nat) :
    bounded Γ.size (fun x => bank (S x) (T x) (f x) (n x)) := by
  apply bounded.keyed (Γ:=Γ) (bounded.range (Γ:=Γ) m)
  intro J Δ π k t l y
  have u (j) : k j ≤ h (π j) :=
    Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (List.mem_range.mp (l j)) (b _))
  apply bounded.keyed (Γ:=Δ) ((q.get t).ids_at y u).bound
  intro K Ω ρ i p z v
  exact (((q.get (t.compose p)).station (p.get y) (fun _ => u _) v z).built
    (fun j => f (π (ρ j)))).1

theorem residents (m : Quick Γ k) (u : ∀ x, k x ≤ h x)
    (v : Quick Γ (fun x => bank (S x) (T x) (f x) (k x))) (i : I → Nat) :
    Resident Γ S T R k i f := by
  intro J Δ π x p t z
  have g := (q.get p).child_at (p.get m) (fun _ => u _) z t
  refine ⟨g,?_⟩
  exact (quick_bank (p.get v) ((p.get m).sub (constant _ 1)) z).congr
    (fun j => bank_read _ (child_lt (t j)) (g.live j))

theorem bank_row (m : Quick Γ k) (u : ∀ x, k x ≤ h x)
    (v : Quick Γ (fun x => bank (S x) (T x) (f x) (k x))) (w : Access Γ f) :
    Makes Γ (fun x => bankRow (S x) (T x) (f x) (k x)) (fun x => (S x).length) := by
  apply ((q.ids_at m u).keyed (w:=fun x => volume (S x) (T x) (k x)) ?_).slow
    (size_soft 2 (fun _ => vol_total ..))
  intro J Δ π x p t z
  have b := q.get p
  have l := b.station (p.get m) (fun _ => u _) z t
  exact l.run (b.residents (p.get m) (fun _ => u _) (p.get v) x) (w.get p)
    (fun _ => (l.good _).volume_allow)
end Cache

end
end Reach.Rails
