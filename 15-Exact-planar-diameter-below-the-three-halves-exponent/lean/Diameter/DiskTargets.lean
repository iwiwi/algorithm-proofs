module

public import Diameter.SolveDisk

@[expose] public section

/-!
# The genuine targets in a parent and outside a child

A new target list is generated for each hole in the full map. Injection
into the parent bounds the number of rows used by its index.
-/

namespace Diameter.Opening

open Planar.QCircuit

variable {X Y F : Type} {G : Layout X Y} {u : Patch G} {face : Y → F}
  {n h f k : Nat} {p : u.p.F} {o : Origin G} {r : Gallery u face n}

abbrev Target (o : Origin G) (r : Gallery u face n) (p : u.p.F) (v : Patch G) :=
  {x : r.V p // r.genuine o x ∧ ¬u.inside (project u x.val) ∧ v.inside (project u x.val)}

namespace Target

variable {v : Patch G}

def point (x : Target o r p v) : o.Point := ⟨project u x.val.val,x.property.1⟩

theorem ext (x y : Target o r p v) (eq : project u x.val.val = project u y.val.val) :
    x = y := Subtype.ext (Subtype.ext (node_unique x.property.2.1 eq))

theorem size (I : Index X n) (t : Enumeration (Target o r p v)) :
    t.n ≤ v.p.h := by
  have bound := t.ix.image_bound I (P:=fun _ => True) (Q:=v.inside)
    (fun z => project u z.val.val) (fun z _ => z.property.2.2) ext
  rw [Index.everything,inside_count] at bound
  exact Nat.le_trans bound v.p.vertices

def exterior : Node u → Bool
  | .inl _ => true
  | .inr _ => false

theorem outside (z : Node u) : exterior z ↔ ¬u.inside (project u z) := by
  cases z with
  | inl x => exact iff_of_true rfl x.property
  | inr d => exact iff_of_false (by simp [exterior]) (fun h => h (u.belongs d))

end Target

namespace Panel

variable (S : G.Sphere face n h f) (l : Panel r o p k) (v : Patch G)

def targets (room : 16*(n+h+f+1) < 2^k) : Meter (Enumeration (Target o r p v)) :=
  let t := Injection.inverse v.p.G.vertices S.vertices v.point
  let a (x : r.V p) :=
    r.genuine o x && Target.exterior x.val && Injection.present t.out (project u x.val)
  have ok (x : r.V p) :
      a x ↔ r.genuine o x ∧ ¬u.inside (project u x.val) ∧ v.inside (project u x.val) := by
    have e := Injection.present_iff (Injection.inverse_spec v.sits.vertices
      v.p.G.vertices S.vertices (k:=k) (by omega)).1 (project u x.val)
    rw [show a x = _ from rfl,Bool.and_eq_true,Bool.and_eq_true,Target.outside,e,and_assoc]
    rfl
  have := Gallery.sizes S r l.sectionAt
  (Enumeration.filtered l.sectionAt.vertices.ix a ok (k:=k) (by omega)).add
    (t.work+10*l.sectionAt.vertices.n+4)

def targetCost :=
  Injection.fee v.p.n n k+10*l.sectionAt.vertices.n+4+Enumeration.fee l.sectionAt.vertices.n k

theorem targets_cost (room : 16*(n+h+f+1) < 2^k) :
    (l.targets S v room).work ≤ l.targetCost v :=
  Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_right
    (Injection.inverse_spec v.sits.vertices v.p.G.vertices S.vertices (k:=k) (by omega)).2 _) _)
    (Enumeration.filtered_cost ..)

end Panel

variable {v : Patch G} {x y : o.Point}

theorem Compact.outside (S : G.Sphere face n h f) (q : Compact u face n o k)
    (inParent : v.inside y.val) (outside : ¬u.inside y.val) :
    ∃ t ∈ q.ps, ∃ z : Target o q.r t.p v, Target.point z = y := by
  let x : Outside u := ⟨y.val,outside⟩
  obtain ⟨p,e⟩ := (touches S.toValid q.r.parts.ok).1 (.inl x)
  obtain ⟨t,m,rfl⟩ := q.all p (outside_hole S q.r.parts.ok x e)
  exact ⟨t,m,⟨⟨.inl x,e.symm⟩,y.property,outside,inParent⟩,rfl⟩

theorem Target.split (S : G.Sphere face n h f) (faith : o.Exact)
    (inChild : u.inside x.val) (z : Target o r p v) {c : Int}
    (opt : Shortest o.original x (Target.point z) c) :
    (∃ (i : Port o u p) (b d : Int), Shortest o.original x (endpoint i) b ∧
      Shortest (r.graph o p) (node r.parts.ok i) z.val d ∧ c = b+d) ∧
    (∀ (i : Port o u p) (b d : Int), Walk o.original x (endpoint i) b →
      Walk (r.graph o p) (node r.parts.ok i) z.val d → c ≤ b+d) := by
  obtain ⟨⟨x,e⟩,a,g,b⟩ := z
  cases x with
  | inr d => exact (g (u.belongs d)).elim
  | inl y =>
    exact last S r.parts.ok faith r.ext (Index.fin _) inChild y.property e.symm opt

end Diameter.Opening
