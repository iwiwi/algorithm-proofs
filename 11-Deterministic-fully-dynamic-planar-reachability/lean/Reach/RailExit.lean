module
public import Reach.RailListing

@[expose] public section

/-! Proving exactness of the explicit fringe arcs and the complete query network. -/
namespace Reach.Rails
open Alg Flux Tape Thirds Bracket
variable {V E F X : Type} {p : Ends V E} {d : Ends F E} {r : Dart E → Dart E}
  {u : E → Nat} {v : V → Nat} {j : Dart E → Nat} {L H : List E} {U : List V} {W : List F}
  {N M : Tree Nat} {S : Foil.Sheet} {T : Foil.Tags} {a : Signal V} {x y z : V}
  {e : E} {w : Dart E} {i k n b : Nat}
variable [DecidableEq V] [DecidableEq F]
  {B : List Nat} {a h m l : Nat} {f : Signal Nat} {D : PredV (Dart (Rail E))}

variable {Z : Overlay} {K : Bank}

namespace Base
variable (g : Base p d r u v j S T L H U W)
include g

theorem crossing_form (t : Foil.Row) :
    t ∈ crossings S T a b h B ↔ ∃ w, outgoingAt p v S T a b h B w ∧
      Foil.form p r u v j w = t := by
  rw [crossings_at]
  constructor
  · rintro ⟨c,m⟩
    obtain ⟨w,t,n,rfl⟩ := (fringe_spec g.tower.table _).mp m
    exact ⟨w,⟨c,t,n⟩,rfl⟩
  rintro ⟨w,⟨c,t,m⟩,rfl⟩
  exact ⟨c,(fringe_spec g.tower.table _).mpr ⟨w,t,m,rfl⟩⟩

variable (q : Ready S T n) (ok : Legal S T B) (s : 6 ≤ a) (z0 : Weld.Enabled (dart j) D f)
include q ok s z0

theorem correct_links (b h) :
    Brush.present (connectors f S T a b h B) =
      Relay.cuts (graph p v j) (whole p v j) (rooms p v j S T a b h B) D := by
  funext x y; apply propext
  rw [connects]
  have l (w : Dart E) : site (graph p v j) (Thirds.inner w) = tip (j w) := by
    rw [graph,relabeled,site_inner]; rfl
  constructor
  · rintro ⟨t,m,e,rfl,rfl⟩
    obtain ⟨w,z,rfl⟩ := (g.crossing_form _).mp m
    have d := (g.link_pass q ok s b h w).mpr z
    exact ⟨Thirds.inner w,d.1,⟨d,(z0 _).mp e⟩,l w,l (twin w)⟩
  rintro ⟨t,_,⟨y,e⟩,rfl,rfl⟩
  obtain ⟨w,m⟩ := slots t
  rcases m with rfl|rfl|rfl
  · exact False.elim (g.spoke_stays q ok s b h w y)
  · exact False.elim (g.spoke_stays q ok s b h w y)
  exact ⟨_,(g.crossing_form _).mpr ⟨w,(g.link_pass q ok s b h w).mp y,rfl⟩,
    (z0 _).mpr e,(l w).symm,(l (twin w)).symm⟩

theorem query_exact [DecidableEq E] (t : Correct S T f B a b (h+1) K Z) :
    Promote.SamePaths (overall p v j D) (exposedGraph K Z f S T a b h B) (roots B) := by
  apply Relay.supply (g.spread q ok a b h) (zones _ _ _ _) (g.whole_gates ok a b h)
    (R:=fun c => read K Z c.val.1 c.val.2) (fetched_at K Z S T a b h B)
    (g.correct_links q ok s z0 b h)
  intro c
  obtain ⟨d,y⟩ := c.property
  obtain ⟨m,l⟩ := front_iff.mp y
  rw [t _ (Nat.lt_succ_of_le d) _ (q.comes m) l]
  exact g.accurate (q.comes m) z0 ok
end Base

end Reach.Rails
