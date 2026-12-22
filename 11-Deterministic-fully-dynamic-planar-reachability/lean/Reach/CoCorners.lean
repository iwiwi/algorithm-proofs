module
public import Reach.OpenFaces

@[expose] public section

/-! Cofaciality on original endpoint keys and the certificate for a single insertion. -/
namespace Reach.Rotation
open Wagner Flux Tape Model
variable {n : Nat} {G H X Y : Graph n} {x y z : Fin n}
variable {A B : Type} {s : Rig A} {p : A → Fin n} {r : Key n → Key n}
variable {u v e : Key n}

def boundary (r : Key n → Key n) (e : Key n) := r e.swap

def joint (X : Graph n) (r : Key n → Key n) (x y : Fin n) :=
  ∃ u v, live X u ∧ u.1 = x ∧ v.1 = y ∧ Orbit (boundary r) u v

theorem face_read {d : Drawing G} (m : agrees d r) (i) :
    ray d (d.s.face i) = boundary r (ray d i) := by
  rw [boundary,←ray_twin,←m]; rfl

theorem face_walk {d : Drawing G} (m : agrees d r) {i} (g : Orbit (boundary r) (ray d i) e) :
    ∃ j, ray d j = e ∧ Orbit d.s.face i j := by
  induction g with
  | nil => exact ⟨_,rfl,.nil⟩
  | step _ e ih =>
    obtain ⟨j,t,w⟩ := ih
    exact ⟨_,(face_read m j).trans ((congrArg _ t).trans e),w.step rfl⟩

theorem touch {d : Drawing (part X x)} (m : agrees d r) (g : joint X r x y) :
    ∃ i j, d.p i = x ∧ d.p j = y ∧ Orbit d.s.face i j := by
  obtain ⟨u,v,t,h,l,w⟩ := g
  have edge : part X x u.1 u.2 := by rw [←h]; exact part_step t
  obtain ⟨i,k⟩ := (ray_image d u).mpr edge
  rw [←k] at w
  obtain ⟨j,q,s⟩ := face_walk m w
  exact ⟨i,j,(congrArg Prod.fst k).trans h,(congrArg Prod.fst q).trans l,s⟩

theorem at_label {d : Drawing (part X x)} (h : used X x) : ∃ i, d.p i = x :=
  (d.at_iff x).mp ((at_on_iff _).mpr ⟨h,.nil⟩)

def inserted (a : Layout X) (Y : Graph n) (x y : Fin n) :=
  ∃ b : Layout Y, ∃ u v : Key n, u.1 = x ∧ v.1 = y ∧ b.r = joinAt x y u v a.r ∧ Gain a b x y

theorem RayMap.restate (m : RayMap s p G r) (e : H = G) : RayMap s p H r := e.symm ▸ m

namespace Gains
variable (q : Gains X Y x y)
include q

theorem add_across (a : Layout X) (l : planar Y) (g : joint X a.r x y) :
    inserted a Y x y := by
  have v : used X x := by
    obtain ⟨u,_,t,h,_⟩ := g
    rw [←h]; exact ⟨_,t⟩
  obtain ⟨d,m⟩ := a.top x v
  obtain ⟨i,j,h,k,w⟩ := touch m g
  have p : Path (ground X) x y := k ▸ (d.edge j).1
  have b := q.miss_part
  rw [at_both p] at b
  obtain ⟨s,t⟩ := chord_good d.flat d.spot h k b.diff w
  have z := (as_rays d m).chord b i j s
  have z := z.restate (congrArg (fun H => attach H x y) (at_both p))
  obtain ⟨g,e,u⟩ := q.install_at a l h k z (.inl i) t
  exact ⟨g,_,_,h,k,e,u⟩

theorem isolated_right (a : Layout X) (l : planar Y) (mx : used X x) (my : ¬used X y) :
    inserted a Y x y := by
  obtain ⟨d,m⟩ := a.top x mx
  obtain ⟨i,h⟩ := at_label (d:=d) mx
  have b := q.miss_part
  rw [at_right_empty my] at b
  have fresh (z) : d.p z ≠ y := fun e => my (e ▸ (show used X (d.p z) from ⟨_,(d.edge z).2.2⟩))
  have s := pendant_star d.spot h b.diff fresh
  have t := d.s.flat_paste seed d.flat seed_flat i false
  have z := (as_rays d m).pendant b i s
  have z := z.restate (congrArg (fun H => attach H x y) (at_right_empty my))
  obtain ⟨g,e,u⟩ := q.install_at a l h rfl z (.inl i) t
  exact ⟨g,_,_,h,rfl,e,u⟩

theorem isolated_both (a : Layout X) (l : planar Y) (mx : ¬used X x) (my : ¬used X y) :
    inserted a Y x y := by
  have z := seed_rays q.added.1 a.r
  have e : endpoints X x y = (fun _ _ => False) :=
    (at_right_empty my).trans (at_isolated mx)
  rw [←e] at z
  obtain ⟨g,t,u⟩ := q.install_at a l rfl rfl z false seed_flat
  exact ⟨g,_,_,rfl,rfl,t,u⟩

end Gains

end Reach.Rotation
