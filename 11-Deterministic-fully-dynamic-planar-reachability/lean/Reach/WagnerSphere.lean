module
public import Reach.SpokeDemand

@[expose] public section

/-! Construct a component sphere atlas directly from the
excluded-minor promise of the input model. -/
namespace Reach.Wagner
open Flux Tape
variable {V : Type} {G : Rel V} {a b : V}

namespace Hub
variable (h : Hub G a b) (d : Drawing (contract G a b)) {i j : d.X}
include h

theorem expand_at {l k} (m : d.p i = a) (t : Ring d.s.r i (i::l ++ j::k))
    (left : absent (wants d b) l) (right : absent (wants d a) k) :
    Nonempty (Drawing G) := by
  have n : i ≠ j := fun e => (List.nodup_append.mp t.once).2.2 _ (.head _) _ (.head _) e
  have r := t.mem.mp (List.mem_append_right _ (.head _))
  have q := ((d.spot _ _).mp r).symm.trans m
  have off : ¬Orbit d.s.face i j := fun e => n (h.unique_hub d m q e)
  let s := d.s.rotate i j
  let p := rename d.s d.p i j b
  have star : locates s p := rename_star d.spot r n (h.fresh d)
  have first : p i = a := (rename_left t (.head _) b).trans m
  have second : p j = b := rename_at _ _ _ _ _
  have stay (z) (w : d.p z ≠ a) : p z = d.p z :=
    rename_old d.spot r n (fun e => w (e.trans q)) b
  have cases (z) (w : d.p z = a) : z ∈ i::l ∨ z ∈ j::k :=
    List.mem_append.mp (t.mem.mpr ((d.spot _ _).mpr (m.trans w.symm)))
  have take (z) (w : d.p z = a) : two a b (p z) := by
    rcases cases z w with g|g
    · exact .inl ((rename_left t g b).trans w)
    exact .inr (rename_right t g b)
  have targets (z) (w : d.p z = a) : p (s.face z) = d.p (d.s.t z) := by
    have f : d.p (d.s.face z) ≠ a := fun e => d.far w ((d.face_label z).symm.trans e)
    have u : d.s.face z ≠ i := fun e => f ((congrArg d.p e).trans m)
    have v : d.s.face z ≠ j := fun e => f ((congrArg d.p e).trans q)
    have e : s.face z = d.s.face z := trade_else u v
    rw [e,stay _ f,d.face_label]
  refine restore_pair h.sym h.irr h.graph star (h.split_live d p stay take)
    (rotate_flat d.flat r off) h.choose.1 first second (turn_join d.s.face_inj off)
    (targets _ m) (targets _ q) (h.neighbor d m).2 (h.neighbor d q).2 ?_
  refine h.needed d rfl stay ?_ ?_
  · intro z w want
    rcases cases z w with g|g
    · exact .inl ((rename_left t g b).trans w)
    have e := (List.mem_cons.mp g).resolve_right (fun h => right _ h want)
    subst z; exact .inr rfl
  intro z w want
  rcases cases z w with g|g
  · have e := (List.mem_cons.mp g).resolve_right (fun h => left _ h want)
    subst z; exact .inr rfl
  exact .inl (rename_right t g b)

include d in
theorem expand : Nonempty (Drawing G) := by
  by_cases w : multiple d
  · obtain ⟨i,j,u,v,m,t,z,q⟩ := h.gates_at d w
    exact h.expand_at d m t z q
  obtain ⟨i,e⟩ := Classical.not_forall.mp w
  obtain ⟨m,f⟩ := Classical.not_imp.mp e
  exact h.lone d m (Classical.byContradiction f)

end Hub

theorem expansion (V : Type) : Expansion V := fun _ _ _ h d => h.expand d

theorem connected_drawing (V : Type) [Listed V] : DrawConnected V :=
  draw_connected (expansion V)

theorem surface_from_planarity : Pairs.SurfaceFromPlanarity :=
  spheres_of_connected (fun n => connected_drawing (Fin n))

end Reach.Wagner

namespace Reach.Pairs
open Thirds Tape Flux Ports Model
variable {n : Nat} {X : Graph n}

theorem planar_surface (legal : planar X) : Surface X :=
  Wagner.surface_from_planarity n X legal

theorem planar_atlas (legal : planar X) : Nonempty (Atlas X) :=
  atlas_of_surface (planar_surface legal)

theorem planar_start (pos : 0 < n) (legal : planar X) :
    ∃ a : Atlas X, ∃ x : Index a, ∃ t i, x.Rebuilt t ∧ WrittenIndex x EmptyCache t i ∧
      bound n 1 1 (21025001*coldRate) 5 (t+i) :=
  at_start Wagner.surface_from_planarity pos legal

end Reach.Pairs
