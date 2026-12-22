module
public import Reach.EulerRig

@[expose] public section

/-! First returns on a subset. At every selected dart, the star
and the boundary permutation survive simultaneous removal of marks. -/
namespace Reach.Wagner
open Flux Tape
variable {X Y : Type} {x y : X} {f : X → X} {g : Y → Y} {a : Y → X} {arc : Y → List X}

theorem line_of_orbit (t : Orbit f x y) : ∃ l, Line f x y l := by
  induction t with
  | nil => exact ⟨_,.stop _⟩
  | step _ e ih =>
    cases e
    obtain ⟨_,u⟩ := ih
    exact ⟨_,u.join (.go (.stop _))⟩

theorem travel (h : Compression f a g arc) (u v : Y) :
    Orbit g u v ↔ Orbit f (a u) (a v) := by
  constructor
  · intro t
    induction t with
    | nil => exact .nil
    | @step w z _ e ih =>
      cases e
      exact ih.trans (h.leg w).walk.endPath
  intro t
  obtain ⟨_,p⟩ := line_of_orbit t
  obtain ⟨_,l,_⟩ := h.split p
  exact l.endPath

theorem onto_eq_inj [Listed X] (h : ∀ y, ran f y) : Inject f := by
  obtain ⟨k,a⟩ := Classical.axiomOfChoice h
  have i : Inject k := by
    intro u v e
    exact (a u).symm.trans ((congrArg f e).trans (a v))
  intro u v e
  obtain ⟨p,rfl⟩ := onto_inj (f:=k) i u
  obtain ⟨q,rfl⟩ := onto_inj (f:=k) i v
  exact congrArg k ((a p).symm.trans (e.trans (a q)))

theorem induced_inj [Listed X] [Listed Y] (i : Inject f) (h : Compression f a g arc) :
    Inject g := by
  apply onto_eq_inj
  intro u
  have back := (travel h _ _).mpr (orb_rev i ((travel h _ _).mp (orbit_edge g u)))
  have last : ∀ a b, Orbit g a b → a = b ∨ ran g b := by
    intro u v q
    cases q with
    | nil => exact .inl rfl
    | @step x _ _ e => exact .inr ⟨x,e⟩
  exact (last _ _ back).elim (fun h => ⟨u,h⟩) id

theorem retained [Listed X] [Listed Y] (i : Inject f) (h : Compression f a g arc)
    (alive : ∀ x, ∃ u, Orbit f x (a u)) : cycles g = cycles f := by
  symm; apply parts_transfer a
  · intro x y
    rw [orb_eq i,orb_eq (induced_inj i h),travel h]
  · intro x
    obtain ⟨u,p⟩ := alive x
    exact ⟨u,(orb_eq i).mpr (orb_rev i p)⟩

namespace Rig
variable (s : Rig X)

abbrev Active := {x // s.t x ≠ x}
def across (x : s.Active) : s.Active :=
  ⟨s.t x,fun h => x.property (s.mate h)⟩
theorem across_back (x : s.Active) : s.across (s.across x) = x := Subtype.ext (s.inv _)

theorem live_face (hit : ∀ x, ∃ y : s.Active, Orbit s.r x y.val) (x : X) :
    ∃ y : s.Active, Orbit s.face x y.val := by
  obtain ⟨y,t⟩ := hit x
  suffices keep : ∀ z, Orbit s.r x z → Orbit s.face x z ∨ ∃ w : s.Active, Orbit s.face x w.val by
    rcases keep _ t with h|h
    · exact ⟨_,h⟩
    exact h
  intro z p
  induction p with
  | nil => exact .inl .nil
  | @step v z _ e ih =>
    rcases ih with q|q
    · by_cases k : s.t v = v
      · exact .inl (q.step ((congrArg s.r k).trans e))
      exact .inr ⟨⟨v,k⟩,q⟩
    exact .inr q

theorem face_pass {r : s.Active → s.Active} {seg : s.Active → List X}
    (c : Compression s.r Subtype.val r seg) :
    ∃ l, Compression s.face Subtype.val (r ∘ s.across) l := by
  have step (u : s.Active) :
      ∃ l, Leg s.face (imageOf (Subtype.val (p:=fun x => s.t x ≠ x))) u.val
        (r (s.across u)).val l := by
    obtain ⟨w,_,h⟩ := c.leg (s.across u)
    refine ⟨_,w,rfl,h.walk.replace ?_,h.hit,h.openRun⟩
    intro v m
    have fix : s.t v = v :=
      Classical.byContradiction fun n => h.openRun v m ⟨⟨v,n⟩,rfl⟩
    exact congrArg s.r fix.symm
  obtain ⟨l,k⟩ := Classical.axiomOfChoice step
  exact ⟨l,c.inject,k⟩

variable [Listed X]
theorem strip (hit : ∀ x, ∃ y : s.Active, Orbit s.r x y.val) :
    ∃ z : Rig s.Active, z.t = s.across ∧
      (∀ x y, Orbit z.r x y ↔ Orbit s.r x.val y.val) ∧
      (∀ x y, Orbit z.face x y ↔ Orbit s.face x.val y.val) ∧
      (∀ x, z.t x ≠ x) ∧ z.mass = s.mass ∧ z.score = s.score := by
  obtain ⟨r,l,c⟩ := compress s.r s.perm _ all (Subtype.val : s.Active → X)
    (fun {_ _} e => Subtype.ext e)
  let z : Rig s.Active := ⟨r,s.across,induced_inj s.perm c,s.across_back⟩
  obtain ⟨_,cf⟩ := s.face_pass c
  have no (x : s.Active) : z.t x ≠ x := fun e => x.property (congrArg Subtype.val e)
  refine ⟨z,rfl,travel c,travel cf,no,?_,?_⟩
  · rw [mass,size_ext (B:=fun _ => True) (fun x => iff_true_intro (no x)),size_all]
    exact pop_sub _
  · have star : cycles z.r = cycles s.r := retained s.perm c hit
    have rim : cycles z.face = cycles s.face := retained s.face_inj cf (s.live_face hit)
    rw [score,score,star,rim]

end Rig
end Reach.Wagner
