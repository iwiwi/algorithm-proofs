module

public import Diameter.Packets

@[expose] public section

namespace Diameter

/-!
# Induced graphs and closures

The vertices reachable by a selected edge have unique representatives
in the compact indexing. The edge relation on this indexing therefore
also gives the right walk relation.
-/

variable {X Y : Type} {i : X → Y} {A : Graph X} {B : Graph Y} {x y : X} {c : Int}

theorem renumber (one : ∀ x y, i x = i y → x = y)
    (mem : ∀ x y c, A x y c ↔ B (i x) (i y) c)
    (hit : ∀ x y c, B x y c → ∃ z, i z = y) :
    Walk A x y c ↔ Walk B (i x) (i y) c := by
  constructor
  · intro w
    induction w with
    | nil => exact .nil _
    | step e _ ih => exact .step ((mem ..).mp e) ih
  have back {l r : Y} {d : Int} (w : Walk B l r d) (x y : X)
      (ex : i x = l) (ey : i y = r) : Walk A x y d := by
    induction w generalizing x with
    | nil =>
      rw [one x y (ex.trans ey.symm)]
      exact .nil _
    | step e _ ih =>
      obtain ⟨z,rfl⟩ := hit _ _ _ e
      subst_vars
      exact .step ((mem ..).mpr e) (ih z rfl rfl)
  exact fun w => back w x y rfl rfl

theorem renumber_dist (same : ∀ x y c, Walk A x y c ↔ Walk B (i x) (i y) c) :
    Shortest A x y c ↔ Shortest B (i x) (i y) c := by
  simp only [Shortest,same]

theorem Shortest.agree {b : Int} (p : Shortest A x y c) (q : Shortest A x y b) :
    c = b := Int.le_antisymm (p.2 _ q.1) (q.2 _ p.1)

def Reaches (A : Graph X) := ∀ x y, ∃ c, Walk A x y c

theorem Reaches.dist (p : Reaches A) (q : ∀ x y c, A x y c → 0 ≤ c) (x y : X) :
    ∃ c, Shortest A x y c := by
  obtain ⟨d,a⟩ := p x y
  exact attains_nonnegative q _ _ _ a

theorem Reaches.matrix (p : Reaches A) (q : ∀ x y c, A x y c → 0 ≤ c) :
    ∃ d, Realizes A d :=
  ⟨fun x y => (p.dist q x y).choose,fun x y => (p.dist q x y).choose_spec⟩

namespace Opening.Live

open Planar.QCircuit Seeded

variable {F : Type} {G : Layout X Y} {u : Patch G} {face : Y → F}
  {n h f k : Nat} {o : Origin G} {r : Gallery u face n}
  {ps : List (Packet r o k)} {x y : Live o u}

theorem retained_hit (x y : o.Point) (c : Int) (e : o.retained u x y c) :
    ∃ z : Live o u, place z = y := by
  obtain ⟨_,_,⟨d,rfl⟩,_,eq,_⟩ := e
  exact full _ (eq ▸ u.belongs d)

theorem walks :
    Walk (net (original o u)) x y c ↔ Walk (o.retained u) (place x) (place y) c :=
  renumber one (fun _ _ _ => mem) retained_hit

theorem metric (S : G.Sphere face n h f) (faithful : o.Exact) (z : covers ps) :
    Shortest (net (augment ps).out) x y c ↔ Shortest o.original (place x) (place y) c := by
  rw [←exact_close S r.parts.ok faithful r.ext (Index.fin _) (inside x) (inside y)]
  apply renumber_dist
  intro x y c
  apply renumber one (fun _ _ _ => augment_iff z)
  rintro a b d (e|⟨_,_,j,_,_,rfl,_⟩)
  · exact retained_hit _ _ _ e
  exact ⟨port j,here j⟩

theorem augmented_reaches (S : G.Sphere face n h f) (faithful : o.Exact)
    (reach : Reaches o.original) (z : covers ps) :
    Reaches (net (augment ps).out) := by
  intro x y
  obtain ⟨d,q⟩ := reach.dist o.nonnegative (place x) (place y)
  exact ⟨d,((metric S faithful z).mpr q).1⟩

theorem original_nonneg (x y : Live o u) (c : Int)
    (e : net (original o u) x y c) : 0 ≤ c := by
  obtain ⟨d,_,_,_,_,rfl⟩ := mem.mp e
  exact o.pos d

theorem augmented_nonneg (z : covers ps) (x y : Live o u) (c : Int)
    (e : net (augment ps).out x y c) : 0 ≤ c := by
  rcases (augment_iff z).mp e with m|⟨_,_,_,_,_,_,q⟩
  · exact original_nonneg _ _ _ (mem.mpr m)
  apply q.1.nonnegative
  rintro _ _ _ ⟨d,_,_,rfl⟩
  exact positive o.pos _

end Opening.Live
end Diameter
