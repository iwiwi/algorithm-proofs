module
public import Reach.EraseRoute

@[expose] public section

/-! Every connected rigid component is ready for every legal insertion within it. -/
namespace Reach.Rotation
open Wagner Flux Tape Model
variable {n : Nat} {G H X Y : Graph n} {x y z : Fin n}

open Rigidity
open Thirds Pairs Ports
variable {r s : Key n → Key n}

theorem joint_in {d : Drawing (part X x)} {f : d.X} (m : agrees d r)
    (u : onFace d f x) (v : onFace d f y) : joint X r x y := by
  obtain ⟨a,p,t⟩ := u
  obtain ⟨b,q,z⟩ := v
  exact ⟨ray d a, ray d b,(d.edge _).2.2,t,z,orbit_map (face_read m) ((same.sym d p).chain d q)⟩

theorem joint_rigid (k : Firm (part X x)) (u : valid X r) (v : valid X s)
    (e : joint X r x y) : joint X s x y := by
  have t : used X x := by
    obtain ⟨a,_,p,w,_⟩ := e
    rw [←w]; exact ⟨_,p⟩
  obtain ⟨d,h⟩ := u x t
  obtain ⟨w,l⟩ := v x t
  obtain ⟨i,j,a,b,c⟩ := touch h e
  obtain ⟨g,_,z⟩ := facial k d w i
  exact joint_in l ((z _).mp ⟨i,same.here _ _,a⟩) ((z _).mp ⟨j,c,b⟩)

theorem Gains.rigid (q : Gains X Y x y) (p : planar Y) (a : Layout X)
    (k : Firm (part X x)) : ready a x y := by
  apply Classical.or_iff_not_imp_left.mpr
  intro m
  obtain ⟨r,h⟩ := initial_rotation p
  exact joint_rigid k (q.delete_valid h) a.top
    (q.joint_skip h (Classical.byContradiction m))

theorem rigid_bound (a : Layout X) (m : Event X Y x y) (p : planar Y)
    (k : Gains X Y x y → Path (ground X) x y → Firm (part X x)) :
    ∃ b : Layout Y, ∃ c, c ≤ 6 ∧ PlaneSteps a.atlas b.atlas c := by
  apply one_budget a m p
  intro q
  by_cases e : Path (ground X) x y
  · exact q.rigid p a (k q e)
  exact .inl e

end Reach.Rotation
