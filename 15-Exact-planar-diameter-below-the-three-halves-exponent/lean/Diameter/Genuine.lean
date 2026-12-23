module

public import Diameter.OpenMetric

@[expose] public section

/-!
# Genuine endpoints

Keep the padded disk for computations. On its genuine endpoints,
a single auxiliary arc may stand for any walk in that disk. This
includes a copy of every original edge, even a non-shortest one.
-/

namespace Diameter

open Planar.QCircuit Multiple

variable {X Y F C : Type} {G : Layout X Y} {u : Patch G} {face : Y → F}

structure Origin (G : Layout X Y) where
  point : X → Bool
  arc : Y → Bool
  w : Y → Int
  pos : ∀ y, 0 ≤ w y
  head : ∀ d, arc d → point (G.vertex d)
  flip : ∀ d, arc (G.rev d) = arc d

namespace Origin

variable (o : Origin G)
abbrev Point := {x : X // o.point x}

def edges (present : Y → Prop) : Graph o.Point := fun x z c =>
  ∃ y, o.arc y ∧ present y ∧ G.End y = x.val ∧ G.vertex y = z.val ∧ o.w y = c

def original : Graph o.Point := o.edges (fun _ => True)
def retained (u : Patch G) := o.edges u.kept

def Exact := ∀ (x y : o.Point) d, Walk (network G o.w) x.val y.val d →
  ∃ c, Walk o.original x y c ∧ c ≤ d

theorem nonnegative (x z : o.Point) (d : Int) (e : o.original x z d) : 0 ≤ d := by
  obtain ⟨y,_,_,_,_,rfl⟩ := e
  exact o.pos y

theorem to_padded {x y : o.Point} {d : Int} (p : Walk o.original x y d) :
    Walk (network G o.w) x.val y.val d := by
  induction p with
  | nil => exact .nil _
  | step h _ ih =>
    obtain ⟨y,_,_,r,l,c⟩ := h
    exact .step ⟨y,r,l,c⟩ ih

end Origin

namespace Opening

open Islands

variable {n h f : Nat} {a : Atlas u} {v : Node u → C} {g : Cell u F → C}
  (o : Origin G)

def Used (g : Cell u F → C) (i : C) := ∃ p, u.p.region.hole p ∧ i = tag g p

def Copy (v : Node u → C) (g : Cell u F → C) :=
  {z : Node u // o.point (project u z) ∧ Used g (v z)}

def real {v : Node u → C} {g : Cell u F → C} (x : Copy o v g) : o.Point :=
  ⟨project u x.val,x.property.1⟩

def auxiliary (a : Atlas u) (v : Node u → C) (g : Cell u F → C) : Graph (Copy o v g) :=
  fun x y c => Walk (opened a o.w) x.val y.val c

theorem expand {x y : Copy o v g} {c : Int} (q : Walk (auxiliary o a v g) x y c) :
    Walk (opened a o.w) x.val y.val c := by
  induction q with
  | nil => exact .nil _
  | step h _ ih => exact h.append ih

theorem optimum {x y : Copy o v g} {c : Int} :
    Shortest (auxiliary o a v g) x y c ↔ Shortest (opened a o.w) x.val y.val c :=
  ⟨fun p => ⟨expand o p.1,fun _ q => p.2 _ (.one q)⟩,
    fun p => ⟨.one p.1,fun _ q => p.2 _ (expand o q)⟩⟩

theorem finite : Attains (auxiliary o a v g) := by
  apply attains_nonnegative
  intro x y d e
  apply Walk.nonnegative (G:=opened a o.w) e
  rintro _ _ _ ⟨z,_,_,rfl⟩
  exact positive o.pos z

def cut (S : G.Sphere face n h f) (t : Labels a.model (Atlas.region u face) v g)
    (faithful : o.Exact) : Cut o.original (o.retained u) (auxiliary o a v g) where
  core x := u.inside x.val
  project := real o
  unique i j no eq := Subtype.ext (node_unique no (congrArg Subtype.val eq))
  retained := by
    rintro x z c ⟨y,p,⟨d,rfl⟩,r,l,w⟩
    refine ⟨?_,?_,⟨_,p,trivial,r,l,w⟩⟩
    · rw [←r,Layout.End,←u.sits.rev]
      exact u.belongs _
    rw [←l]
    exact u.belongs _
  lift := by
    rintro x z c ⟨y,p,_,r,l,w⟩
    by_cases hot : u.kept y
    · exact .inl ⟨_,p,hot,r,l,w⟩
    obtain ⟨b,eq⟩ := (touches S.toValid t).hit (a.slot y)
    have found : Used g (v (a.slot y)) := ⟨b,missing_hole S t hot eq,eq⟩
    have same : v (a.model.End (.inl y)) = v (a.slot y) := (t.edge (.inl y)).symm
    have left := (a.finish y).trans r
    have right := (a.maps y).trans l
    let i : Copy o v g := ⟨a.model.End (.inl y),
      by rw [left]; exact x.property,by rw [same]; exact found⟩
    let j : Copy o v g := ⟨a.slot y,by rw [right]; exact z.property,found⟩
    exact .inr ⟨i,j,Subtype.ext left,Subtype.ext right,.one ⟨.inl y,rfl,rfl,w⟩⟩
  simulate := fun i j _ e => faithful (real o i) (real o j) _ (projected S.toValid e)

end Opening
end Diameter
