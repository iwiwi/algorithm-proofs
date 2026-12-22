module
public import Reach.FirmMap

@[expose] public section

/-! If a hub is removed, every gap between spokes borders one residual face. Its active departures have pairwise distinct vertex labels. -/
namespace Reach.Rigidity
open Wagner Flux Tape
variable {V : Type} {G : Rel V} {a b c : V}
variable (k : Firm G) (d : Drawing G) {x y z f g : d.X}

include k

theorem lift_gap (m : d.p x = a) (p : same d x y)
    (n : d.p y ≠ a) : Orbit (hide d.s d.p a).face (d.s.t x) y := by
  unfold same at p
  induction p with
  | nil => exact (n m).elim
  | @step u v r e ih =>
    by_cases l : d.p u = a
    · obtain rfl := visit k d (m.trans l.symm) r
      have q : ¬ internal d.s d.p a (d.s.t x) :=
        fun z => z.2 (by rw [d.s.inv,m])
      exact .edge ((hide_outside q).trans e)
    have j : internal d.s d.p a u :=
      ⟨l,fun f => n ((congrArg d.p e.symm).trans ((d.face_label u).trans f))⟩
    exact (ih l).step ((hide_inside j).trans e)

theorem on_rim (l : d.p x = a) (r : d.p y = a) :
    Orbit (hide d.s d.p a).face (d.s.t x) (d.s.t y) := by
  have e := (d.spot x y).mpr (l.trans r.symm)
  clear r
  induction e with
  | nil => exact .nil
  | @step u v w e ih =>
    have m := ((d.spot _ _).mp w).symm.trans l
    have h := lift_gap k d (d.r_at m)
      (y:=d.s.t u) (orb_rev d.s.face_inj (.edge (d.face_mate u))) (d.far m)
    exact ih.trans (orb_rev (hide d.s d.p a).face_inj (by rw [←e]; exact h))

theorem rim_step (m : d.p x = a) : internal d.s d.p a (d.s.face x) := by
  refine ⟨(d.face_label x).symm ▸ d.far m,?_⟩
  intro e
  have t : d.s.t (d.s.face x) = x :=
    d.simple _ _ (e.trans m.symm) (by rw [d.s.inv,d.face_label])
  have f := congrArg d.s.t t
  rw [d.s.inv] at f
  exact no_one k d x (visit k d (d.spot.next x).symm
    ((orbit_edge _ x).step (by rw [f]; exact d.face_mate x))).symm

theorem rim_compare {u v : d.X} (l : d.p x = a) (r : d.p y = a)
    (i : same d x u) (j : same d y v)
    (p : internal d.s d.p a u) (q : internal d.s d.p a v) (e : d.p u = d.p v) :
    u = v := by
  have t := lift_gap k d l i p.1
  have s := lift_gap k d r j q.1
  exact visit_hidden k d p q e
    (((orb_rev (hide d.s d.p a).face_inj t).trans (on_rim k d l r)).trans s)

theorem induced (l : onFace d f (d.p x)) (r : onFace d f (d.p (d.s.t x))) :
    arc d f x := by
  obtain ⟨y,h,m⟩ := l
  obtain ⟨z,t,q⟩ := r
  by_cases w : d.p (d.s.t z) = d.p x
  · right
    have e : z = d.s.t x := d.simple z _ q (by rw [d.s.inv,w])
    rw [←e]; exact t
  have p : internal d.s d.p (d.p x) z := ⟨fun e => d.different x (e.symm.trans q),w⟩
  have u := rim_compare k d m rfl ((same.sym d h).chain d t)
    (same.next d x) p (rim_step k d rfl) (q.trans (d.face_label _).symm)
  left
  rw [u] at t
  exact Path.trans t (orb_rev d.s.face_inj (orbit_edge _ _))

theorem intersect (w : ¬same d f g) (a1 : onFace d f a) (a2 : onFace d g a)
    (b1 : onFace d f b) (b2 : onFace d g b) (n : b ≠ a) : G b a := by
  obtain ⟨x,l,m⟩ := a1
  obtain ⟨y,r,t⟩ := a2
  obtain ⟨u,p,z⟩ := b1
  obtain ⟨v,q,h⟩ := b2
  by_cases e : d.p (d.s.t u) = a
  · exact (d.joins _ _).mpr ⟨u,d.active _,z,e⟩
  by_cases j : d.p (d.s.t v) = a
  · exact (d.joins _ _).mpr ⟨v,d.active _,h,j⟩
  have i := rim_compare k d m t ((same.sym d l).chain d p)
    ((same.sym d r).chain d q) ⟨fun f => n (z.symm.trans f),e⟩
      ⟨fun f => n (h.symm.trans f),j⟩ (z.trans h.symm)
  subst v
  exact (w (p.chain d (same.sym d q))).elim

end Reach.Rigidity
