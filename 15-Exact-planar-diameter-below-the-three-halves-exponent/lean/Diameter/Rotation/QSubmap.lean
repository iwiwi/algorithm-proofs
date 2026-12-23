module

public import Diameter.Rotation.QSkip

@[expose] public section

/- Adapted from the rotation-system library in
   Breaking the Two-Thirds Barrier for Online Dynamic Planar Distances
   (Apache License 2.0). Modified for Lean 4.37 and the module system.
   See NOTICE and LICENSE. -/

namespace Planar.QCircuit.Layout
open Planar.Target

variable {V D F : Type} {A : Layout V D} {face : D → F} {n h f : Nat}

def Active (A : Layout V D) (S : D → Prop) (v : V) := ∃ d, S d ∧ A.vertex d = v

def Joined (A : Layout V D) (S : D → Prop) :=
  ∀ P : V → Prop, (∀ d, S d → P (A.vertex d) → P (A.End d)) →
    ∀ x y, A.Active S x → A.Active S y → P x → P y

structure Restriction (A : Layout V D) (face : D → F) where
  ok : A.Valid face
  keep : D → Prop
  sym : A.Sym keep
  has : ∃ d, keep d
  joined : A.Joined keep

namespace Restriction
variable (s : A.Restriction face)

abbrev Vertex := {v // A.Active s.keep v}
abbrev Dart := {d // s.keep d}

def origin (x : s.Dart) : s.Vertex := ⟨A.vertex x.val,_,x.property,rfl⟩

def rev (x : s.Dart) : s.Dart := ⟨A.rev x.val,(s.sym _).mp x.property⟩

noncomputable def small : Layout s.Vertex s.Dart :=
  ⟨s.origin,s.rev,s.ok.stars.jump s.keep⟩

abbrev Face := Moves s.small.next

noncomputable def label : s.Dart → s.Face := starts s.small.next

theorem dual (d : s.Dart) : s.small.rev (s.small.rev d) = d :=
  Subtype.ext (s.ok.dual _)

theorem stars : Orbits s.small.rot s.small.vertex := by
  constructor
  · rintro ⟨v,d,hd,rfl⟩
    exact ⟨⟨d,hd⟩,rfl⟩
  · intro d e
    constructor
    · exact fun eq => s.ok.stars.close s.keep d e (congrArg Subtype.val eq)
    · intro h
      exact Along.invariant (u:=s.small.vertex)
        (fun t => Subtype.ext (s.ok.stars.same s.keep t)) h

theorem linked : s.small.Linked := by
  intro P step x y p
  let L v := ∀ hv, P (⟨v,hv⟩ : s.Vertex)
  have main : ∀ d, s.keep d → L (A.vertex d) → L (A.End d) :=
    fun d hd a _ => step ⟨d,hd⟩ (a _)
  exact s.joined L main x.val y.val x.property y.property (fun _ => p) _

theorem next_one (I : Index D h) : ∀ d e, s.small.next d = s.small.next e → d = e := by
  intro d e eq
  have one := (I.subtype s.keep).onto_inj s.stars.onto
  have same : s.small.rev d = s.small.rev e := one _ _ eq
  rw [←s.dual d,←s.dual e,same]

theorem valid (I : Index D h) : s.small.Valid s.label where
  dual := s.dual
  different d eq := s.ok.different d.val (congrArg Subtype.val eq)
  stars := s.stars
  regions := (I.subtype _).moves (s.next_one I)
  link := s.linked

theorem step (d : s.Dart) :
    Skip A.rot s.keep (A.next d.val) (s.small.next d).val :=
  s.ok.stars.advance _ (s.small.rev d)

theorem retain (d : s.Dart) (t : s.keep (A.next d.val)) :
    (s.small.next d).val = A.next d.val :=
  (s.step d).unique (.hit t)

theorem transfer {X : Type} (u : F → X)
    (glue : ∀ d, ¬s.keep d → u (face d) = u (face (A.rev d))) (d : s.Dart) :
    u (face (s.small.next d).val) = u (face d.val) := by
  have g (e) (p : ¬s.keep e) : u (face e) = u (face (A.rot e)) := by
    rw [across s.ok]
    exact glue _ p
  have t := (s.step d).invariant (fun y => u (face y)) g
  rw [s.ok.regions.fixed] at t
  exact t.symm

def Same (x y : F) :=
  ∀ Q : F → Prop, (∀ d, ¬s.keep d → Q (face d) = Q (face (A.rev d))) → Q x = Q y

theorem glue (I : Index D h) {d e : s.Dart} (h : s.label d = s.label e) :
    s.Same (face d.val) (face e.val) :=
  fun Q keep => Along.invariant (u:=fun x : s.Dart => Q (face x.val))
    (s.transfer Q keep) (((s.valid I).regions.iff _ _).mp h)

theorem visible (x : F) : ∃ d : s.Dart, s.Same x (face d.val) := by
  obtain ⟨d,hd⟩ := s.has
  let P y := ∃ d : s.Dart, s.Same y (face d.val)
  have step : ∀ e, P (face e) → P (face (A.rev e)) := by
    rintro e ⟨u,h⟩
    by_cases keep : s.keep e
    · exact ⟨s.rev ⟨e,keep⟩,fun _ _ => rfl⟩
    · exact ⟨u,fun Q g => (g _ keep).symm.trans (h Q g)⟩
  exact s.ok.mirror.link P step (face d) x ⟨⟨d,hd⟩,fun _ _ => rfl⟩

end Restriction
end Planar.QCircuit.Layout
