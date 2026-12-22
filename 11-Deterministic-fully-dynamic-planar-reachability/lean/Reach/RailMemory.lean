module
public import Reach.RailLight

@[expose] public section

/-! Names and incidence counts for the full entries are uniform over all masks and all stored home sets. -/
namespace Reach.Rails
open Alg Bracket
noncomputable section
variable {S : Foil.Sheet} {T : Foil.Tags} {k i m n R h a b : Nat} {f : Flux.Signal Nat}
open Word
variable {I J K : Type} {Γ : Env I} {Δ : Env J} {Ω : Env K} {π : J → I}
  {S : I → Foil.Sheet} {T : I → Foil.Tags} {B C L : I → List Nat}
  {x y z i j k n m a b h R : I → Nat} {f g : I → Flux.Signal Nat}

theorem bound_homes (q : bounded Γ.size B) (S : I → Foil.Sheet) (T : I → Foil.Tags)
    (k i : I → Nat) :
    bounded Γ.size (fun j => homes (S j) (T j) (k j) (i j) (B j)) := by
  apply bounded.transform (Γ:=Γ) (op:=fun _ => center)
  · exact q.subset (fun _ _ m => (mem_iff.mp (unique_mem.mp m)).1)
  exact fun _ _ _ _ _ t => (fast_center t).bound

namespace Station
variable (q : Station Γ S T R k i)
include q

theorem nav : Sweeps.Nav Γ (fun x => Bay.view (page (S x) (T x) (k x) (i x))) :=
  Bay.nav (S:=fun x => page (S x) (T x) (k x) (i x)) q.seats
    (fun x => ((Classical.choice (q.good x)).g.usable (q.live x)).once)

theorem memory (f : I → Flux.Signal Nat) (v : bounded Γ.size B) :
    bounded Γ.size (fun j => full (S j) (T j) (f j) (B j) (k j) (i j)) := by
  simp only [full_eq]
  exact (q.built f).1.pair (Promote.held (fun j => feed (S j) (T j) (f j) (B j) (k j) (i j))
    (bound_homes v S T k i) q.nav).codes

theorem count (f : I → Flux.Signal Nat) (v : bounded Γ.size B)
    (m : ∀ j, (homes (S j) (T j) (k j) (i j) (B j)).length ≤ b j) :
    Soft Γ (fun j => Relay.weight (full (S j) (T j) (f j) (B j) (k j) (i j)))
      (fun j => border (S j) (T j) (k j) (i j) + markup (b j)) := by
  have t := Promote.held (fun j => feed (S j) (T j) (f j) (B j) (k j) (i j))
    (bound_homes v S T k i) q.nav
  simp only [full_eq,Relay.weight]
  exact ((q.built f).2.boost (fun _ => Nat.le_add_right ..)).plus
    (t.count.boost (fun j => by
      rw [Promote.size,Nat.add_comm]
      exact Nat.add_le_add ((q.good j).fit (q.live j)) (sq_le (m j))))
end Station

end
end Reach.Rails
