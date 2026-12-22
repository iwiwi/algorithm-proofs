module
public import Reach.ErasedCorners

@[expose] public section

/-! An alternate path is a walk in the map with the proposed link erased. -/
namespace Reach.Rotation
open Wagner Flux Tape Model
variable {n : Nat} {G H X Y : Graph n} {x y z : Fin n}
namespace Gains
variable (q : Gains X Y x y)
variable (d : Drawing (part Y x)) {r : Key n → Key n} {i : d.X}
include q

theorem alternate (a : ray d i = (x,y)) (p : Path (ground X) x y) :
    (d.s.unpair i).group i (d.s.t i) := by
  have l : d.p i = x := congrArg Prod.fst a
  have h : d.p (d.s.t i) = y := congrArg Prod.snd a
  refine linked_walk (s:=d.s.unpair i) (p:=d.p) (G:=part X x) d.spot ?_ ?_
  · intro u v m
    obtain ⟨b,_,e,k⟩ := (d.joins _ _).mp (q.sub_part _ _ _ m)
    have g : ray d b = (u,v) := Prod.ext e k
    have f : ¬(ray d b = (x,y) ∨ ray d b = (y,x)) := by
      rw [g]
      exact fun t => (q.is_new _ (q.more (u,v) m.2.2)).mp t m.2.2
    have n : b ≠ i := fun t => f (.inl (t.symm ▸ a))
    have w : b ≠ d.s.t i := fun t => f (.inr (by rw [t,ray_twin,a]; rfl))
    rw [ink]
    refine ⟨b,?_,e,?_⟩
    · rw [d.s.unpair_other n w]; exact d.active _
    rw [d.s.unpair_other n w,k]
  rw [l,h]
  exact component_region (ground_both X) x x y .nil p

theorem deleted (a : ray d i = (x,y)) (z : d.X) : ¬ live X (ray d z) ↔
    z = i ∨ z = d.s.t i := by
  rw [←q.is_new (ray d z) (d.edge z).2.2]
  have e : ray d (d.s.t i) = (y,x) := by rw [ray_twin,a]; rfl
  rw [←a,←e]
  exact or_congr ⟨ray_inj _,congrArg _⟩ ⟨ray_inj _,congrArg _⟩

theorem beyond (a : ray d i = (x,y)) (p : Path (ground X) x y)
    (z : d.X) (m : ¬live X (ray d z)) : live X (ray d (d.s.r z)) := by
  apply Classical.byContradiction
  intro t
  have f := ray_inj d (q.unique_new (d.edge _).2.2 t (d.edge _).2.2 m (d.spot.next _))
  have e := q.alternate d a p
  rcases (q.deleted d a _).mp m with rfl|rfl
  · exact (d.s.unpair _).leaf_mark (d.s.unpair_l _) e (d.active _) f
  exact (d.s.unpair _).leaf_mark (d.s.unpair_r _) ((d.s.unpair _).back e) (d.active _).symm f

end Gains

end Reach.Rotation
