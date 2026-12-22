module
public import Reach.FaceMeeting

@[expose] public section

/-! A face edge set is peripheral. Any shading of the remaining edges that agrees at vertices off the face is constant. -/
namespace Reach.Rigidity
open Wagner Flux Tape
variable {V : Type} {G : Rel V} {a b c : V}

theorem one_break {A B : Type} {r : A → A} [Listed A] (i : Inject r)
    {P T : PredV A} {h : A → B} {x y}
    (walk : Orbit r x y) (l : P x) (u : P y)
    (only : ∀ a b, Orbit r a b → P a → T a → P b → T b → a = b)
    (step : ∀ a, P (r a) → ¬T (r a) → P a ∧ h a = h (r a)) :
    h x = h y := by
  have go (z v) (path : Orbit r z v) (m : P v)
      (all : ∀ b, Orbit r z b → P b → T b → b = z) : h z = h v := by
    induction path with
    | nil => rfl
    | @step a b p e ih =>
      by_cases t : T b
      · exact congrArg h (all _ (p.step e) m t).symm
      cases e
      have q := step _ m t
      exact (ih q.1).trans q.2
  by_cases k : ∃ b, Orbit r x b ∧ P b ∧ T b
  · obtain ⟨b,w,p,q⟩ := k
    have all (v) (t : Orbit r b v) (m : P v) (n : T v) :=
      (only _ _ t p q m n).symm
    have back := orb_rev i w
    exact (go b x back l all).symm.trans (go b y (back.trans walk) u all)
  exact go x y walk u (fun b w p t => (k ⟨b,w,p,t⟩).elim)

variable (k : Firm G) (d : Drawing G) {x y z f g : d.X}

structure Shade (d : Drawing G) (f : d.X) (c : d.X → Bool) : Prop where
  same_edge : ∀ z, ¬arc d f z → c z = c (d.s.t z)
  same_vertex : ∀ i j, ¬onFace d f (d.p i) → d.p i = d.p j → c i = c j

include k

theorem exit_unique (t : same d x y) (l : ¬arc d f x) (u : onFace d f (d.p x))
    (r : ¬arc d f y) (v : onFace d f (d.p y)) : x = y := by
  by_cases e : d.p x = d.p y
  · exact visit k d e t
  obtain ⟨z,p,q,h,k'⟩ := meet_pair k d (g:=x) (fun i => l (.inl i))
    u (same.tail d (same.here d x)) v (same.tail d t) e
  rcases k' with i|i
  · have j := visit k d p.symm i
    exact (l (j.symm ▸ h)).elim
  have j := same_vertex k d i t q
  exact (r (j ▸ arc.mate d h)).elim

theorem outside_face {c} (h : Shade d f c)
    (w : same d x y) (l : ¬arc d f x) (r : ¬arc d f y) : c x = c y := by
  refine one_break (P:=fun z => ¬arc d f z) (T:=fun z => onFace d f (d.p z))
    d.s.face_inj w l r (fun _ _ => exit_unique k d) ?_
  intro i _ n
  have off : ¬onFace d f (d.p (d.s.t i)) := fun a => n (show onFace d f (d.p (d.s.face i)) from (d.face_label i).symm ▸ a)
  have t : ¬arc d f i := fun a => off (arc.tail d (arc.mate d a))
  exact ⟨t,(h.same_edge _ t).trans (h.same_vertex _ _ off (d.face_label _).symm)⟩

theorem face_spare (t : ¬same d f x) (l : arc d f x) : ¬arc d f (d.s.face x) := by
  intro q
  have z := single_arc k d t l (same.here d x) q (same.next d x)
  exact d.different x ((congrArg d.p z).trans (d.face_label _))

end Reach.Rigidity
