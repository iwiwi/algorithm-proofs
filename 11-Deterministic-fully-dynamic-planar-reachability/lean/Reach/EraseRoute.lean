module
public import Reach.ErasePath

@[expose] public section

/-! Skip the two marks in the face traversal after an edge deletion. -/
namespace Reach.Rotation
open Wagner Flux Tape Model
variable {n : Nat} {G H X Y : Graph n} {x y z : Fin n}

def hop (x y : Fin n) (r : Key n → Key n) (e : Key n) :=
  if e = (x,y) ∨ e = (y,x) then r e else e
namespace Gains
variable (q : Gains X Y x y)
variable (d : Drawing (part Y x)) {r : Key n → Key n} {i : d.X}
include q

theorem hop_live (s : agrees d r) (a : ray d i = (x,y)) (p : Path (ground X) x y)
    (z : d.X) :
    live X (hop x y r (ray d z)) ∧ (hop x y r (ray d z)).1 = d.p z := by
  unfold hop
  split
  next w =>
    rw [←s]
    exact ⟨q.beyond d a p z ((q.is_new (ray d z) (d.edge z).2.2).mp w),d.spot.next _⟩
  next w =>
    refine ⟨Classical.byContradiction fun t => w ((q.is_new (ray d z) (d.edge z).2.2).mpr t),rfl⟩

theorem erase_next (s : agrees d r) (a : ray d i = (x,y)) (p : Path (ground X) x y)
    (z : d.X) :
    Orbit (boundary (skip x y r)) (hop x y r (ray d z))
      (hop x y r (ray d ((d.s.unpair i).face z))) := by
  have key := q.is_new (ray d z) (d.edge z).2.2
  by_cases m : live X (ray d z)
  · have ok : hop x y r (ray d z) = ray d z := ite_eq_right (fun t => (key.mp t) m)
    have n : ¬(z = i ∨ z = d.s.t i) := fun t => (q.deleted _ a _).mpr t m
    have e := d.s.unpair_other (a:=i) (x:=z) (fun t => n (.inl t)) (fun t => n (.inr t))
    rw [ok,Rig.face,Function.comp_apply,e]
    change Orbit _ _ (hop x y r (ray d (d.s.r (d.s.t z))))
    rw [s,ray_twin]
    exact .edge rfl
  have e : (d.s.unpair i).t z = z := by
    rcases (q.deleted _ a _).mp m with rfl | rfl
    · exact d.s.unpair_l _
    exact d.s.unpair_r _
  have u : hop x y r (ray d z) = r (ray d z) := ite_eq_left (key.mpr m)
  have v : hop x y r (ray d (d.s.r z)) = ray d (d.s.r z) := ite_eq_right (fun w =>
    (q.is_new (ray d (d.s.r z)) (d.edge _).2.2).mp w (q.beyond d a p _ m))
  rw [u,Rig.face,Function.comp_apply,e]
  change Orbit _ _ (hop x y r (ray d (d.s.r z)))
  rw [v,s]; exact .nil

omit d in
theorem joint_skip (v : valid Y r) (p : Path (ground X) x y) : joint X (skip x y r) x y := by
  obtain ⟨d,s⟩ := v x ⟨_,q.added⟩
  obtain ⟨i,a⟩ := (ray_image d (x,y)).mpr (part_step q.added)
  have t := q.alternate d a p
  have w := d.s.erased (d.active i) t d.planar
  have l := q.hop_live d s a p i
  have b := q.hop_live d s a p (d.s.t i)
  refine ⟨_,_,l.1,l.2.trans (congrArg Prod.fst a),b.2.trans (congrArg Prod.snd a),?_⟩
  generalize d.s.t i = j at w ⊢
  clear b
  induction w with
  | nil => exact .nil
  | @step a' b' _ e ih => cases e; exact ih.trans (q.erase_next d s a p a')

end Gains

end Reach.Rotation
