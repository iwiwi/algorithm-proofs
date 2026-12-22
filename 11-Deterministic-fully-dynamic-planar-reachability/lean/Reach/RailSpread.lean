module
public import Reach.RailHighest

@[expose] public section

/-! The selected classes partition every center and tip of the whole phase graph. -/
namespace Reach.Rails
open Alg Flux Tape Thirds Bracket
variable {V E F X : Type} {p : Ends V E} {d : Ends F E} {r : Dart E → Dart E}
  {u : E → Nat} {v : V → Nat} {j : Dart E → Nat} {L H : List E} {U : List V} {W : List F}
  {N M : Tree Nat} {S : Foil.Sheet} {T : Foil.Tags} {a : Signal V} {x y z : V}
  {e : E} {w : Dart E} {i k n b : Nat}
variable [DecidableEq V] [DecidableEq F]
  {B : List Nat} {a h m l : Nat} {f : Signal Nat} {D : PredV (Dart (Rail E))}

noncomputable section
def whole (p : Ends V E) (v : V → Nat) (j : Dart E → Nat) :=
  zone p v j (fun _ => true)
def rooms (p : Ends V E) (v : V → Nat) (j : Dart E → Nat)
    (S T a b h B) (w : Seat S T a b h B) :=
  areaOf p v j S T w.val.1 w.val.2
def openAt (p : Ends V E) (v : V → Nat) (j : Dart E → Nat)
    (S T a b h B) (w : Seat S T a b h B) :=
  terminals p v j S T w.val.1 w.val.2 B
def overall (p : Ends V E) (v : V → Nat) (j : Dart E → Nat) (D) :=
  Relay.land (graph p v j) (whole p v j) D
def roots (B : List Nat) := fun x => x ∈ B.map center

namespace Base
variable (g : Base p d r u v j S T L H U W)
include g

theorem all_rails (e : Rail E) : internal (graph p v j) (whole p v j) e = true := by
  change keep p v j (fun _ => true) e = true
  rw [kept g.tower.table.vertex g.tower.table.name]
  rfl

theorem all_arcs (D) :
    overall p v j D = Weld.arcs (graph p v j) (fun _ => true) D := by
  rw [overall,Relay.land,show internal (graph p v j) (whole p v j) = fun _ => true from
    funext g.all_rails]

variable (q : Ready S T n) (ok : Legal S T B)
include q ok

theorem spread (a b h) :
    Weld.Partition (whole p v j) (rooms p v j S T a b h B) :=
  part (A:=portion v S T a b h B) g.tower.table.vertex g.tower.table.name
    (fun _ _ _ => rfl) (fun _ _ x => g.conflict q ok x)

omit q in
theorem whole_gates (a b h) :
    Relay.Gates (graph p v j) (whole p v j) (rooms p v j S T a b h B)
      (roots B) (openAt p v j S T a b h B) := by
  refine ⟨?_,fun _ _ => g.inside ok,fun _ _ e => .inl e,?_⟩
  · intro x m
    obtain ⟨y,l,rfl⟩ := List.mem_map.mp m
    obtain ⟨z,rfl⟩ := g.vertex (ok _ l)
    exact in_zone.mpr ⟨.inl z,rfl,rfl⟩
  intro i x t m
  obtain ⟨y,l,rfl⟩ := List.mem_map.mp m
  obtain ⟨z,rfl⟩ := g.vertex (ok _ l)
  exact .inr (home_iff.mpr ⟨_,l,(g.at_center z).mp t,rfl⟩)

theorem spoke_in (s : 6 ≤ a) (b h) (w : Dart E) :
    ∃ c : Seat S T a b h B, internal (graph p v j)
      (rooms p v j S T a b h B c) (.inl w) = true := by
  obtain ⟨c,h⟩ := g.seated q ok s b h (site p w)
  exact ⟨c,(kept_spoke g.tower.table.vertex g.tower.table.name w).trans h⟩
end Base
end

end Reach.Rails
