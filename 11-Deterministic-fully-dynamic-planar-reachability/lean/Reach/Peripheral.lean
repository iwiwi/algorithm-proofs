module
public import Reach.OutsideShade

@[expose] public section

/-! Extend an exterior shading to the whole dart graph. The only possible break on each star occurs just past the chosen face. -/
namespace Reach.Rigidity
open Wagner Flux Tape
variable {V : Type} {G : Rel V} {a b c : V}
variable (k : Firm G) (d : Drawing G) {x y z f g : d.X}

variable {c : d.X → Bool}

open Classical in
noncomputable def spareOnFace (d : Drawing G) (f x : d.X) :=
  if arc d f x then d.s.face x else x

open Classical in
noncomputable def spareAtStar (d : Drawing G) (f x : d.X) :=
  if same d f x then d.s.r x else x

noncomputable def paint (d : Drawing G) (f : d.X) (c : d.X → Bool) :=
  c ∘ spareOnFace d f ∘ spareAtStar d f

theorem face_moves (f x : d.X) : same d x (spareOnFace d f x) := by
  unfold spareOnFace
  split
  · exact same.next d x
  exact same.here d x

theorem star_moves (f x : d.X) : d.p (spareAtStar d f x) = d.p x := by
  unfold spareAtStar
  split
  · exact d.spot.next _
  rfl

include k

theorem spare_face (m : ¬same d f x) : ¬arc d f (spareOnFace d f x) := by
  unfold spareOnFace
  split
  next h => exact face_spare k d m h
  next h => exact h

theorem spare_star (f x : d.X) : ¬same d f (spareAtStar d f x) := by
  unfold spareAtStar
  split
  next h => exact fun q => no_one k d x (same_vertex k d q h (d.spot.next _))
  next h => exact h

theorem face_constant (h : Shade d f c) (m : ¬same d f x) (p : same d x y) :
    c (spareOnFace d f x) = c (spareOnFace d f y) := by
  have n : ¬same d f y := fun t => m (t.chain d (same.sym d p))
  exact outside_face k d h (((same.sym d (face_moves d f x)).chain d p).chain d
    (face_moves d f y)) (spare_face k d m) (spare_face k d n)

theorem star_constant (h : Shade d f c) (e : d.p x = d.p y) :
    paint d f c x = paint d f c y := by
  let P := fun z => ¬same d f z
  let T := fun z => ∃ a, d.s.r a = z ∧ same d f a
  let s := c ∘ spareOnFace d f
  have p := (d.spot _ _).mpr (((star_moves d f x).trans e).trans (star_moves d f y).symm)
  refine one_break (h:=s) (P:=P) (T:=T) d.s.perm p (spare_star k d _ _)
    (spare_star k d _ _) ?_ ?_
  · rintro i j w _ ⟨a,rfl,q⟩ _ ⟨b,rfl,t⟩
    exact congrArg _ (same_vertex k d q t
      (((d.spot.next a).symm.trans ((d.spot _ _).mp w)).trans (d.spot.next b)))
  intro i m n
  have t : ¬same d f i := fun w => n ⟨i,rfl,w⟩
  have off : ¬arc d f i := fun g => ((arc_at d _ _).mp g).elim t m
  have u : ¬arc d f (d.s.t i) := fun g => off (by
    have a := arc.mate d g; rwa [d.s.inv] at a)
  have v := face_constant k d h (fun w => u (.inl w)) (twin_next d i)
  have e1 : spareOnFace d f (d.s.t i) = d.s.t i := ite_eq_right u
  have e2 : spareOnFace d f i = i := ite_eq_right off
  rw [e1] at v
  exact ⟨t,(congrArg c e2).trans ((h.same_edge i off).trans v)⟩

theorem paint_at_twin (h : Shade d f c) (x : d.X) (m : same d f x) :
    paint d f c x = paint d f c (d.s.t x) := by
  have n : ¬same d f (d.s.t x) :=
    fun t => other_side k d x ((same.sym d m).chain d t)
  have v := face_constant k d h n (twin_next d x)
  simp only [paint,Function.comp_apply,spareAtStar,ite_eq_left m,ite_eq_right n]
  exact v.symm

theorem paint_edge (h : Shade d f c) (x : d.X) :
    paint d f c x = paint d f c (d.s.t x) := by
  by_cases m : same d f x
  · exact paint_at_twin k d h x m
  by_cases n : same d f (d.s.t x)
  · have e := paint_at_twin k d h _ n
    rw [d.s.inv] at e
    exact e.symm
  have u : ¬arc d f x := fun w => w.elim m n
  have v : ¬arc d f (d.s.t x) := fun w => w.elim n (by rw [d.s.inv]; exact m)
  simp only [paint,Function.comp_apply,spareAtStar,ite_eq_right m,ite_eq_right n]
  simp only [spareOnFace,ite_eq_right u,ite_eq_right v]
  exact h.same_edge _ u

theorem peripheral (h : Shade d f c) (l : ¬arc d f x) (r : ¬arc d f y) :
    c x = c y := by
  have walk := d.connected x y
  suffices paint d f c x = paint d f c y by
    have a : ¬same d f x := fun g => l (.inl g)
    have b : ¬same d f y := fun g => r (.inl g)
    simp only [paint,Function.comp_apply,spareAtStar,ite_eq_right a,ite_eq_right b] at this
    simpa only [spareOnFace,ite_eq_right l,ite_eq_right r] using this
  clear l r
  induction walk with
  | nil => rfl
  | @step u v _ e ih =>
    rcases e with rfl|rfl
    · exact ih.trans (star_constant k d h (d.spot.next _).symm)
    exact ih.trans (paint_edge k d h _)

end Reach.Rigidity
