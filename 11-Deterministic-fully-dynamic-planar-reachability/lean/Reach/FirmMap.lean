module
public import Reach.EasyInsert

@[expose] public section

/-! Incidence uniqueness before and after the removal of a vertex. -/
namespace Reach.Rigidity
open Wagner Flux Tape
variable {V : Type} {G : Rel V} {a b c : V}

def ample (G : Rel V) := ∀ u v w, ∃ x, endAt G x ∧ x ≠ u ∧ x ≠ v ∧ x ≠ w

structure Firm (G : Rel V) : Prop where
  sym : both G
  simple : clean G
  safe : strong G
  enough : ample G

theorem Firm.robust (k : Firm G) : robust G := by
  intro x
  have e : one x = two x x := by funext u; simp [one,two]
  rw [e]
  exact k.safe x x

theorem Firm.spare (k : Firm G) (u : endAt G a) (n : a ≠ b) (m : a ≠ c) :
    ∃ v, G a v ∧ v ≠ b ∧ v ≠ c := by
  obtain ⟨x,w,p,q,r⟩ := k.enough a b c
  have t := k.safe b c a x ⟨u,fun f => f.elim n m⟩ ⟨w,fun f => f.elim q r⟩
  obtain ⟨y,z,g,_,e,h,_⟩ := first_exit (A:=one a) t rfl p
  change y = a at g; subst y
  exact ⟨z,e,fun i => h.2 (.inl i),fun i => h.2 (.inr i)⟩

variable (k : Firm G) (d : Drawing G) {x y z f g : d.X}

def same (d : Drawing G) (x y : d.X) := Orbit d.s.face x y
def onFace (d : Drawing G) (f : d.X) (u : V) := ∃ x, same d f x ∧ d.p x = u
def arc (d : Drawing G) (f x : d.X) := same d f x ∨ same d f (d.s.t x)

theorem same.sym (w : same d x y) : same d y x := orb_rev d.s.face_inj w
theorem same.chain (p : same d x y) (q : same d y z) : same d x z := Path.trans p q
theorem same.here (d : Drawing G) (x) : same d x x := Path.nil
theorem same.next (d : Drawing G) (x) : same d x (d.s.face x) := orbit_edge _ _
theorem same.tail (v : same d f x) : onFace d f (d.p x) := ⟨x,v,rfl⟩
theorem same.head (v : same d f x) : onFace d f (d.p (d.s.t x)) :=
  ⟨_,Path.step v rfl,d.face_label x⟩
theorem arc.mate (v : arc d f x) : arc d f (d.s.t x) := by
  rw [arc,d.s.inv]
  exact v.symm
theorem arc.tail (v : arc d f x) : onFace d f (d.p x) := by
  rcases v with v|v
  · exact same.tail d v
  have e := same.head d v
  rwa [d.s.inv] at e

include k

theorem visit (e : d.p x = d.p y) (w : same d x y) : x = y := by
  have m : leftOver G (one (d.p x)) (d.p (d.s.t x)) := ⟨d.present _,(d.different x).symm⟩
  have n : leftOver G (one (d.p x)) (d.p (d.s.t y)) :=
    ⟨d.present _,fun t => d.different y (e.symm.trans t.symm)⟩
  exact simple_visit d.planar d.spot e w (fun _ h => h.2) (d.covers_on _)
    m (k.robust _ _ _ m n)

theorem same_vertex (u : same d f x) (v : same d f y) (e : d.p x = d.p y) : x = y :=
  visit k d e ((same.sym d u).chain d v)

theorem visit_hidden (p : internal d.s d.p a x) (q : internal d.s d.p a y)
    (e : d.p x = d.p y) (w : Orbit (hide d.s d.p a).face x y) : x = y := by
  let A := leftOver G (two a (d.p x))
  have m : A (d.p (d.s.t x)) :=
    ⟨d.present _,fun t => t.elim p.2 (d.different x).symm⟩
  have n : A (d.p (d.s.t y)) :=
    ⟨d.present _,fun t => t.elim q.2 (fun j => d.different y (e.symm.trans j.symm))⟩
  have cov := hide_cover d (a:=a) (P:=A) (fun _ t f => t.2 (.inl f))
  refine simple_visit (hide_planar _ _ _ d.planar) d.spot e w
    (fun _ t f => t.2 (.inr f)) cov ?_ ?_
  · rw [hide_keep p]; exact m
  rw [hide_keep p,hide_keep q]; exact k.safe _ _ _ _ m n

theorem no_two (x : d.X) : d.s.r (d.s.r x) ≠ x := by
  intro eq
  obtain ⟨v,e,m,n⟩ := k.spare (d.present x) (d.different x)
    ((d.spot.next x).symm ▸ d.different (d.s.r x) : d.p x ≠ d.p (d.s.t (d.s.r x)))
  obtain ⟨u,_,l,t⟩ := (d.joins _ _).mp e
  have p := (d.spot _ _).mpr l.symm
  have one := walk_in (P:=fun z => z=x ∨ z=d.s.r x) (fun z g =>
    g.elim (fun a => .inr (congrArg d.s.r a)) (fun a => .inl ((congrArg d.s.r a).trans eq)))
      (.inl rfl) p
  rcases one with rfl|rfl
  · exact m t.symm
  exact n t.symm

theorem no_one (x : d.X) : d.s.r x ≠ x := fun t => no_two k d x ((congrArg _ t).trans t)

end Reach.Rigidity
