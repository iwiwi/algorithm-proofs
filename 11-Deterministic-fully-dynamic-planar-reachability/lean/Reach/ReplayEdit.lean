module
public import Reach.ReplayWrite

@[expose] public section

/-! Origin, selected repairs and temporary read promotion. The replay cache has a single directory replacing the combination of cold and changed keys. -/
namespace Reach.Replay
open Alg
variable {X Y : Type} {u v x y i j n : Nat} {E F : Wave.Arcs}
open Rails Alg Bracket
variable {S : Foil.Sheet} {T : Foil.Tags} {k i m n R h a b d : Nat}
  {B C P : List Nat} {f g : Flux.Signal Nat} {Z : Overlay}

def origin (S T f d D) := fill S T f [] D (ids S T) .tip d
def edit (S T f B P a b d D Z) :=
  fill S T f B D (fun k => uniques (targets S T B P a b k)) Z d

theorem origin_ok (q : Ready S T R) (f a b d) :
    Consistent S T f [] a b d (origin S T f d (book S T d)) := by
  apply complete q (by simp [Legal]) (Nat.le_refl _)
  intro m _ i live _ missing
  exact False.elim (missing live)

theorem Consistent.advance (z : Consistent S T f B a b d Z) (q : Ready S T R)
    (e : Change S T f g B C P) :
    Consistent S T g C a b d (edit S T g C P a b d (book S T d) Z) := by
  apply complete q e.new (Nat.le_refl _)
  intro k u i live ok skip
  exact (z k u i live (e.earlier ok)).trans
    (stable e q (fun w => skip (unique_mem.mpr (selected.mpr ⟨w,ok⟩))))

open Flux Thirds Tape
variable {V E F : Type} {p : Flux.Ends V E} {d' : Flux.Ends F E} {r : Dart E → Dart E}
  {u : E → Nat} {v : V → Nat} {j : Dart E → Nat} {L H : List E} {U : List V} {W : List F}
  {D : PredV (Dart (Rail E))} [DecidableEq V] [DecidableEq E] [DecidableEq F]
  {world : Base p d' r u v j S T L H U W}

theorem exit (w : Base p d' r u v j S T L H U W)
    (q : Ready S T R) (ok : Legal S T B) (s : 6 ≤ a) (z0 : Weld.Enabled (dart j) D f)
    (t : Consistent S T f B a b (h+1) Z) :
    Promote.SamePaths (overall p v j D) (exposedGraph .tip Z f S T a b h B) (roots B) := by
  apply Relay.supply (w.spread q ok a b h) (zones _ _ _ _) (w.whole_gates ok a b h)
    (R:=fun c => Rails.read .tip Z c.val.1 c.val.2) (fetched_at .tip Z S T a b h B)
    (w.correct_links q ok s z0 b h)
  intro c
  obtain ⟨d,y⟩ := c.property
  obtain ⟨m,l⟩ := front_iff.mp y
  rw [t _ (Nat.lt_succ_of_le d) _ (q.comes m) l]
  exact (meaning w (q.comes m) z0 ok).2

end Reach.Replay
