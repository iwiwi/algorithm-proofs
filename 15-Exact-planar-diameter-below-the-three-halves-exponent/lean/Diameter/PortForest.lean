module

public import Diameter.SignalForest

@[expose] public section

/-!
# Reaching every genuine vertex without artificial edges

All genuine boundary copies are roots. For a target off the cut
follow an original walk from a genuine retained point. At each step
a vertex on the cut may use a fresh root. Off the cut its copy is
unique, and the original dart reaches precisely that copy.
-/

namespace Diameter.Opening.Gallery

open Planar.QCircuit Islands

variable {X Y F : Type} {G : Layout X Y} {u : Patch G} {face : Y → F}
  {n h f k W : Nat} {p : u.p.F} {o : Origin G} {r : Gallery u face n}
  {H : X → Nat}

def genuine (r : Gallery u face n) (o : Origin G) (x : r.V p) := o.point (project u x.val)

def start (r : Gallery u face n) (o : Origin G) (x : r.V p) :=
  match x.val with
  | .inl a => !o.point a.val
  | .inr _ => true

def keep (r : Gallery u face n) (o : Origin G) (d : r.D p) := o.arc (raw u d.val)

theorem on (x : r.V p) (h : u.inside (project u x.val)) : r.start o x := by
  rcases x with ⟨x|d,_⟩
  · exact (x.property h).elim
  rfl

theorem along (r : Gallery u face n) (o : Origin G) (p : u.p.F)
    (conn : Reaches o.original) (i : Port o u p) :
    SignalForest.Reachable (r.map p) (r.start o) (r.keep o) := by
  intro P root step
  have reach (y : o.Point) :
      ∀ v : r.V p, project u v.val = y.val → P v := by
    obtain ⟨cost,z⟩ := conn (endpoint i) y
    apply z.snoc_induction (fun x _ => ∀ v : r.V p, project u v.val = x.val → P v)
    · intro v h
      exact root _ (on _ (by rw [h];exact u.belongs _))
    intro x y a b prev e v h
    by_cases hit : u.inside (project u v.val)
    · exact root _ (on _ hit)
    obtain ⟨d,q,_,left,right,_⟩ := e
    have eq : v.val = r.a.slot d := node_unique hit (h.trans ((r.a.maps d).trans right).symm)
    let e : r.D p := ⟨.inl d,v.property.trans (congrArg r.parts.v eq)⟩
    have dst : v = (r.map p).vertex e := Subtype.ext eq
    rw [dst]
    exact step e q (prev _ ((r.a.finish d).trans left))
  intro v
  by_cases yes : r.genuine o v
  · exact reach ⟨_,yes⟩ v rfl
  apply root
  rcases v with ⟨x|d,_⟩
  · change ¬o.point x.val = true at yes
    simp [start,yes]
  rfl

theorem root_port (S : G.Sphere face n h f) (x : r.V p) (a : r.genuine o x)
    (h : r.start o x) : ∃ i : Port o u p, node r.parts.ok i = x := by
  rcases x with ⟨x|d,e⟩
  · change (!o.point x.val) = true at h
    change o.point x.val = true at a
    simp [a] at h
  have eq : u.p.face d = p := unique S r.ext r.parts.ok (Index.fin _)
    ((on_corner r.parts.ok d).symm.trans e.symm)
  exact ⟨⟨d,eq,a⟩,rfl⟩

theorem ends (q : Graded o W H)
    (d : r.D p) (good : r.keep o d) :
    r.genuine o ((r.map p).vertex d) ∧ r.genuine o ((r.map p).End d) ∧
    r.edge o d ≤ (W : Int) ∧ r.edge o ((r.map p).rev d) ≤ (W : Int) := by
  have head (d : r.D p) (ok : o.arc (raw u d.val)) :
      r.genuine o ((r.map p).vertex d) ∧ r.edge o d ≤ (W : Int) := by
    change o.point (project u (r.a.model.vertex d.val)) ∧ charge u o.w d.val ≤ _
    rw [sameHead,samePrice]
    exact ⟨o.head _ ok,q.small _ ok⟩
  have flip : o.arc (raw u ((r.map p).rev d).val) := by
    change o.arc (raw u (r.a.reverse d.val))
    change o.arc (raw u d.val) at good
    cases h : d.val with
    | inl y =>
      rw [h] at good
      rw [Atlas.reverse]
      split
      next x v =>
        have eq := (r.a.found ..).mp v
        simp only [raw,eq,o.flip]
        exact good
      exact (o.flip y).trans good
    | inr x =>
      rw [h,raw,o.flip] at good
      exact good
  exact ⟨(head d good).1,(head _ flip).1,(head d good).2,(head _ flip).2⟩

end Diameter.Opening.Gallery
