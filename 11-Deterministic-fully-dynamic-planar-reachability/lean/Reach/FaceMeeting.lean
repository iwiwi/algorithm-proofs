module
public import Reach.PolyFaces

@[expose] public section

/-! Distinct faces of a rigid skeleton intersect in at most a single vertex or one shared edge. -/
namespace Reach.Rigidity
open Wagner Flux Tape
variable {V : Type} {G : Rel V} {a b c : V}
variable (k : Firm G) (d : Drawing G) {x y z f g : d.X}

theorem twin_next (x : d.X) : same d (d.s.t x) (d.s.r x) := Path.edge (d.face_mate _)

theorem arc_at (f x : d.X) : arc d f x ↔ same d f x ∨ same d f (d.s.r x) :=
  or_congr Iff.rfl ⟨fun t => t.chain d (twin_next d _),
    fun t => t.chain d (same.sym d (twin_next d _))⟩

theorem disjoint_at (off : ¬same d f g) (u : same d f x) (v : same d g x) : False :=
  off (u.chain d (same.sym d v))

include k

theorem other_side (x : d.X) : ¬same d x (d.s.t x) := by
  intro h
  exact no_one k d x (visit k d (d.spot.next x).symm (h.chain d (twin_next d x))).symm

theorem shared_out (off : ¬same d f g) (u : same d f x) (v : same d g (d.s.t x))
    (w : arc d f y) (q : arc d g y) (e : d.p y = d.p x) : y = x := by
  have vh := v.chain d (twin_next d _)
  rcases (arc_at d _ _).mp w with w|w
  · exact same_vertex k d w u e
  rcases (arc_at d _ _).mp q with q|q
  · have a := same_vertex k d w u ((d.spot.next _).trans e)
    have b := same_vertex k d q vh (e.trans (d.spot.next _).symm)
    rw [b] at a
    exact (no_two k d x a).elim
  exact (disjoint_at d off w q).elim

theorem shared_unique (off : ¬same d f g) (u : arc d f x) (v : arc d g x)
    (w : arc d f y) (q : arc d g y) (e : d.p y = d.p x) : y = x := by
  rcases u with l|l <;> rcases v with r|r
  · exact (disjoint_at d off l r).elim
  · exact shared_out k d off l r w q e
  · exact shared_out k d (fun h => off (same.sym d h)) r l q w e
  exact (disjoint_at d off l r).elim

theorem common_endpoints (off : ¬same d f g) (u : arc d f x) (v : arc d g x)
    (p : onFace d f a) (q : onFace d g a) :
    a = d.p x ∨ a = d.p (d.s.t x) := by
  by_cases e : a = d.p x
  · exact .inl e
  have t := k.sym (intersect k d off (arc.tail d u) (arc.tail d v) p q e)
  obtain ⟨y,_,i,j⟩ := (d.joins _ _).mp t
  have l := induced k d (i.symm ▸ arc.tail d u) (j.symm ▸ p)
  have r := induced k d (i.symm ▸ arc.tail d v) (j.symm ▸ q)
  obtain rfl := shared_unique k d off u v l r i
  exact .inr j.symm

theorem no_more_edges (off : ¬same d f g) (u : arc d f x) (v : arc d g x)
    (w : arc d f y) (q : arc d g y) : y = x ∨ y = d.s.t x := by
  rcases common_endpoints k d off u v (arc.tail d w) (arc.tail d q) with r|r
  · exact .inl (shared_unique k d off u v w q r)
  exact .inr (shared_unique k d off (arc.mate d u) (arc.mate d v) w q r)

theorem single_arc (off : ¬same d f g) (u : arc d f x) (v : same d g x)
    (p : arc d f y) (q : same d g y) : x = y := by
  rcases no_more_edges k d off u (.inl v) p (.inl q) with e|e
  · exact e.symm
  subst y
  exact (other_side k d x ((same.sym d v).chain d q)).elim

theorem meet_pair (off : ¬same d f g) (a1 : onFace d f a) (a2 : onFace d g a)
    (b1 : onFace d f b) (b2 : onFace d g b) (ne : a ≠ b) :
    ∃ x, d.p x = a ∧ d.p (d.s.t x) = b ∧ arc d f x ∧ arc d g x := by
  obtain ⟨x,_,p,q⟩ := (d.joins _ _).mp (intersect k d off b1 b2 a1 a2 ne)
  subst a; subst b
  exact ⟨x,rfl,rfl,induced k d a1 b1,induced k d a2 b2⟩

end Reach.Rigidity
