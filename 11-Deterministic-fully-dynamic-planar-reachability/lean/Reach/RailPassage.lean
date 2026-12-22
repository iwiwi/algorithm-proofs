module
public import Reach.RailSpread

@[expose] public section

/-! At the query frontier a center-to-tip edge is never external. A tip-to-tip edge is external precisely at an outgoing dart. -/
namespace Reach.Rails
open Alg Flux Tape Thirds Bracket
variable {V E F X : Type} {p : Ends V E} {d : Ends F E} {r : Dart E → Dart E}
  {u : E → Nat} {v : V → Nat} {j : Dart E → Nat} {L H : List E} {U : List V} {W : List F}
  {N M : Tree Nat} {S : Foil.Sheet} {T : Foil.Tags} {a : Signal V} {x y z : V}
  {e : E} {w : Dart E} {i k n b : Nat}
variable [DecidableEq V] [DecidableEq F]
  {B : List Nat} {a h m l : Nat} {f : Signal Nat} {D : PredV (Dart (Rail E))}

noncomputable section
def pass (p : Ends V E) (v : V → Nat) (j : Dart E → Nat) (S T a b h B) :=
  Weld.saved (graph p v j) (whole p v j) (rooms p v j S T a b h B)

def outgoingAt (p : Ends V E) (v : V → Nat) (S T a b h B) (w : Dart E) :=
  ∃ c : Seat S T a b h B, idAt v S T c.val.1 (site p w) = c.val.2 ∧
    idAt v S T c.val.1 (site p (twin w)) ≠ c.val.2

namespace Base
variable (g : Base p d r u v j S T L H U W) (q : Ready S T n) (ok : Legal S T B)
    (s : 6 ≤ a)
include g q ok s

theorem spoke_stays (b h) (w : Dart E) :
    ¬ pass p v j S T a b h B (.inl w) := by
  obtain ⟨c,t⟩ := g.spoke_in q ok s b h w
  exact fun m => Bool.noConfusion ((m.2 c).symm.trans t)

theorem link_pass (b h) (w : Dart E) :
    pass p v j S T a b h B (.inr w.1) ↔ outgoingAt p v S T a b h B w := by
  have mem (c : Seat S T a b h B) :
      internal (graph p v j) (rooms p v j S T a b h B c) (.inr w.1) = true ↔
        portion v S T a b h B c (site p w) = true ∧
        portion v S T a b h B c (site p (twin w)) = true := by
    change keep p v j (portion v S T a b h B c) (.inr w.1) = true ↔ _
    rw [kept_link g.tower.table.vertex g.tower.table.name w,Bool.and_eq_true_iff]
  constructor
  · intro d
    obtain ⟨c,t⟩ := g.seated q ok s b h (site p w)
    exact ⟨c,at_cell.mp t,fun r => Bool.noConfusion ((d.2 c).symm.trans
      ((mem c).mpr ⟨t,at_cell.mpr r⟩))⟩
  rintro ⟨c,t,u⟩
  refine ⟨g.all_rails _,fun i => Bool.eq_false_iff.mpr (fun e => ?_)⟩
  obtain ⟨l,m⟩ := (mem i).mp e
  have z : c = i := g.conflict q ok _ (at_cell.mpr t) l
  subst c
  exact u (at_cell.mp m)
end Base
end

end Reach.Rails
