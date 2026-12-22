module
public import Reach.ReadSubmap

@[expose] public section

/-! Deletion on endpoint keys skips just one dart at each affected star. -/
namespace Reach.Rotation
open Wagner Flux Tape Model
variable {n : Nat} {G H X Y : Graph n} {x y z : Fin n}
open Thirds Pairs Ports
variable {a : Layout X} {b : Layout Y}

def skip (x y : Fin n) (r : Key n → Key n) (e : Key n) :=
  if r e = (x,y) ∨ r e = (y,x) then r (r e) else r e

theorem inherited_key {d : Drawing H} {v : Drawing G} {j : v.X → d.X}
    (l : ∀ x, v.p x = d.p (j x)) (m : ∀ x, j (v.s.t x) = d.s.t (j x)) (x) :
    ray v x = ray d (j x) := by
  simp only [ray,l,m]

open Classical in
theorem one_skip {D E : Type} {r : D → D} {s : E → E} {j : E → D} {f}
    (c : Compression r j s f) (x)
    (t : ran j (r (j x)) ∨ ran j (r (r (j x)))) :
    j (s x) = (if _ : ran j (r (j x)) then r (j x) else r (r (j x))) := by
  obtain ⟨_,_,p⟩ := c.leg x
  split
  next h => exact (p.unique ⟨.stop _,h,by simp⟩).1
  next h =>
    exact (p.unique ⟨.go (.stop _),t.resolve_left h,fun _ m => (List.mem_singleton.mp m).symm ▸ h⟩).1

namespace Gains
variable (q : Gains X Y x y)
include q

theorem is_new (e) (m : live Y e) :
    (e = (x,y) ∨ e = (y,x)) ↔ ¬live X e := by
  constructor
  · rintro (rfl|rfl)
    · exact q.fresh
    exact fun t => q.fresh (ground_both X t)
  exact (q.just _ m).resolve_left

theorem unique_new {e f} (l : live Y e) (u : ¬live X e) (r : live Y f) (v : ¬live X f)
    (w : e.1 = f.1) : e = f := by
  have ne := q.added.1
  rcases (q.is_new e l).mpr u with rfl|rfl <;>
    rcases (q.is_new f r).mpr v with rfl|rfl <;> simp_all [Ne.symm ne]

theorem sub_part (z : Fin n) (u v : Fin n) (m : part X z u v) : part Y z u v :=
  ⟨q.rise m.1,q.rise m.2.1,q.more (u,v) m.2.2⟩

theorem sub_next {d : Drawing (part Y z)} {v : Drawing (part X z)}
    (inc : inherited d v) {r : Key n → Key n} (t : agrees d r) :
    agrees v (skip x y r) := by
  classical
  obtain ⟨j,l,m,c,f,w⟩ := inc
  intro i
  have k := inherited_key l m
  let e := j i
  have old (u) : live Y (ray d u) := (d.edge _).2.2
  have new (u) (h : d.p u = d.p e) : ran j u ↔ live X (ray d u) := by
    rw [c]
    have path := (v.edge i).1
    rw [l] at path
    have p : Path (ground X) z (d.p u) := h.symm ▸ path
    exact ⟨fun n => n.2.2,fun n => ⟨p,p.step n,n⟩⟩
  have i1 := new (d.s.r e) (d.spot.next _)
  have i2 := new (d.s.r (d.s.r e)) ((d.spot.next _).trans (d.spot.next _))
  have go : ran j (d.s.r e) ∨ ran j (d.s.r (d.s.r e)) := by
    rw [i1,i2]
    apply Classical.or_iff_not_imp_left.mpr
    intro n
    apply Classical.byContradiction
    intro h
    have v := q.unique_new (old _) n (old _) h (d.spot.next _).symm
    have u := d.s.perm (ray_inj d v)
    exact n (i1.mp ⟨i,u⟩)
  have why := one_skip w i go
  rw [k,k,skip,←t,←t]
  change ray d (j (v.s.r i)) = (if ray d (d.s.r e) = (x,y) ∨ ray d (d.s.r e) = (y,x)
    then ray d (d.s.r (d.s.r e)) else ray d (d.s.r e))
  by_cases n : ran j (d.s.r e)
  · have no := mt (q.is_new _ (old (d.s.r e))).mp (fun h => h (i1.mp n))
    rw [ite_eq_right no,why,dite_eq_left n]
  have yes := (q.is_new _ (old _)).mpr (mt i1.mpr n)
  rw [ite_eq_left yes,why,dite_eq_right n]

theorem delete_valid {r} (t : valid Y r) : valid X (skip x y r) := by
  intro z m
  obtain ⟨d,g⟩ := t z (q.up m)
  obtain ⟨v,e⟩ := subdrawing d ((ground_both X).on _) (q.sub_part z)
    (region_linked (component_region (ground_both X) z)) (part_live m)
  exact ⟨v,q.sub_next e g⟩

theorem remove (b : Layout Y) :
    ∃ a : Layout X, a.r = skip x y b.r ∧ a.a = b.a ∧ Gain a b x y := by
  have saved : addresses X b.a := ⟨fun e m => b.slots.1 _ (q.more _ m),
    fun e m f w => b.slots.2 _ (q.more _ m) _ (q.more _ w)⟩
  refine ⟨⟨_,_,q.delete_valid b.top,saved⟩,rfl,rfl,q,fun _ _ => rfl,?_⟩
  intro e _
  change skip x y b.r e = _ ∨ _
  unfold skip
  split
  · exact .inr (by assumption)
  exact .inl rfl

end Gains

end Reach.Rotation
