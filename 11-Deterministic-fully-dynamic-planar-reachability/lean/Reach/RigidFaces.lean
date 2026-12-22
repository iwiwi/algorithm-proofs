module
public import Reach.FaceInterior

@[expose] public section

/-! A rigid graph has the same unoriented face boundaries in every drawing. -/
namespace Reach.Rigidity
open Wagner Flux Tape Model
variable {n : Nat} {G : Graph n}

variable (k : Firm G) (d w : Drawing G) {x y f : d.X} {g : w.X}

include k

theorem only_exit (p : same d f x) (e : d.p y = d.p (d.s.t x))
    (u : y ≠ d.s.t x) (q : arc d f y) : y = d.s.face x := by
  have m := p.chain d (same.next _ _)
  rcases (arc_at d f y).mp q with q|q
  · exact same_vertex k d q m (e.trans (d.face_label _).symm)
  exact (u (d.s.perm (same_vertex k d q m
    (((d.spot.next y).trans e).trans (d.face_label x).symm)))).elim

theorem second_exit (p : arc d f x) :
    ∃ y, d.p y = d.p x ∧ y ≠ x ∧ arc d f y := by
  rcases (arc_at d _ _).mp p with p|p
  · obtain ⟨y,rfl⟩ := onto_inj d.s.perm x
    exact ⟨y,(d.spot.next y).symm,(no_one k d y).symm,(arc_at d _ _).mpr (.inr p)⟩
  exact ⟨_,d.spot.next _,no_one k d _,.inl p⟩

theorem fill (start : arc w g (send d w f)) (sub : ∀ z, arc w g (send d w z) → arc d f z)
    (p : same d f x) : arc w g (send d w x) := by
  unfold same at p
  induction p with
  | nil => exact start
  | @step a b walk next ih =>
    cases next
    have l := arc.mate w ih
    rw [←send_mate] at l
    obtain ⟨u,e,n,r⟩ := second_exit k w l
    obtain ⟨y,rfl⟩ := send_onto d w u
    rw [send_tail,send_tail] at e
    have z := only_exit k d walk e (fun h => n (congrArg _ h)) (sub _ r)
    rwa [z] at r

theorem facial (f : d.X) : ∃ g : w.X,
    (∀ z, arc d f z ↔ arc w g (send d w z)) ∧
    (∀ a, onFace d f a ↔ onFace w g a) := by
  obtain ⟨g,l,h⟩ := inner_face d w k f
  have ok (z) : arc d f z ↔ arc w g (send d w z) := by
    refine ⟨?_,h _⟩
    rintro (p|p)
    · exact fill k d w l h p
    have v := arc.mate w (fill k d w l h p)
    rwa [←send_mate,d.s.inv] at v
  refine ⟨g,ok,?_⟩
  intro a
  constructor
  · rintro ⟨x,p,rfl⟩
    have v := arc.tail w ((ok x).mp (.inl p))
    rwa [send_tail] at v
  rintro ⟨z,p,rfl⟩
  obtain ⟨y,rfl⟩ := send_onto d w z
  rw [send_tail]
  exact arc.tail d ((ok y).mpr (.inl p))

end Reach.Rigidity
