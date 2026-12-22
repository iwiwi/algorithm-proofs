module
public import Reach.WheelOp

@[expose] public section

/-! Complete cost of the subcubic expansion and low-congestion selection. -/
namespace Reach.Wheel
open Flux Tape Alg Ports
variable {V E F : Type} {f : Frame V F E}
  {L : List E} {U : List V} {W : List F} {x y : Dart E} {i k n R : Nat}
variable {I J : Type} {Γ : Env I} {Δ : Env J} {π : J → I}
  {D : I → Needles} {a : I → Needle} {i k b m r : I → Nat} {T : I → Tree Nat}

def start (D : Needles) (R : Nat) := (draw D,Foil.tags (draw D) R)

theorem make_index (q : Quick Γ D) :
    Makes Γ (fun i => index (D i)) (fun i => (D i).length) := by
  apply (q.map (m:=fun _ (a : Needle) => (a.2.2,a.1))
    (fun _ _ _ _ _ a => a.second.second.pair a.first)).join
  intro J Δ π p z
  exact z.table.relax (by intro i; simp)

theorem make_draw (q : Quick Γ D) :
    Makes Γ (fun i => draw (D i)) (fun i => (D i).length) := by
  apply (make_index q).join
  intro J Δ π p t
  exact (p.get q).flatThin (op:=fun i => emit (index (D (π i))))
    (fun _ _ _ k _ a => few_emit (k.get t) a)

theorem make_start (q : Quick Γ D) (l : Quick Γ r)
    (z : bounded Γ.size (fun i => (D i).length)) :
    Makes Γ (fun i => start (D i) (r i)) (fun i => (D i).length) := by
  apply (make_draw q).join
  intro J Δ π p t
  have b := ((constant Γ 3).bound.mul z).le (fun i => draw_bound (D i))
  exact (t.cost _).pair ((Foil.make_tags t (p.get l) (p.small b)).slow
    (Soft.reindex p (((tinyConst Γ 3).multiplied _).weaken (fun i => draw_bound (D i)))))

end Reach.Wheel
