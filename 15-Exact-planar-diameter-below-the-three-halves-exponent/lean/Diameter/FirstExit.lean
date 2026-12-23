module

public import Diameter.SampleLabels
public import Diameter.Exterior

@[expose] public section

/-!
# First exits of tiny pieces

Reverse a walk, preserving its length. The last-entry lemma on the
reversed graph gives the first-exit formula, even if a shortest walk
later returns to the interior arbitrarily many times. The same reversal
is used for the dimension bound on columns.
-/

namespace Diameter

open Planar.QCircuit

variable {V D F : Type} {A : Layout V D} {face : D → F} {G H : Graph V}
  {δ : V → V → Int} {x y : V} {c : Int}

def rev (G : Graph V) : Graph V := fun x y => G y x

theorem Walk.rev (p : Walk G x y c) : Walk (Diameter.rev G) y x c := by
  induction p with
  | nil => exact .nil _
  | @step x y z a b e _ ih =>
    rw [Int.add_comm]
    exact ih.append (Walk.one e)

theorem Shortest.rev (s : Shortest G x y c) : Shortest (Diameter.rev G) y x c :=
  ⟨s.1.rev,fun _ w => s.2 _ w.rev⟩

theorem Realizes.rev (s : Realizes G δ) :
    Realizes (Diameter.rev G) (fun x y => δ y x) := fun x y => (s y x).rev

theorem Drawn.rev (s : Drawn G A) (ok : A.Valid face) : Drawn (Diameter.rev G) A := by
  intro x y w e
  obtain ⟨d,l,r⟩ := s _ _ _ e
  exact ⟨A.rev d,r,by rw [Layout.End,ok.dual,l]⟩

namespace Columns

open Meter RowTable

variable {a : Library} {p : Ports} {l : Array Int} {n i j R U : Nat}
  {u : V} {site port : Nat → V}

structure Model (a : Library) (p : Ports) (n : Nat) (δ : V → V → Int)
    (port site : Nat → V) : Prop where
  good : Good a p
  normalized : val a (key p 0) 0 = 0
  numbers : ∀ i, i < n → ∀ j, j < p.size → dist a p i j = δ (port j) (site i)

/-- Local information about one source. Every port, including the
source itself if it is a port, occurs at least once in the listing. -/
structure Piece (G H : Graph V) (p : Ports) (l : Array Int)
    (u : V) (port : Nat → V) (n : Nat) (site : Nat → V) where
  region : Region (rev G) (rev H)
  origin : region.inside u
  ports : ∀ x, region.port x → ∃ j, j < p.size ∧ port j = x
  real : ∀ j, j < p.size → region.port (port j)
  localDist : ∀ j, j < p.size → Shortest H u (port j) (read l j).out
  exterior : ∀ i, i < n → ¬region.inside (site i) ∨ region.port (site i)

theorem first_exit (δok : Realizes G δ) (m : Model a p n δ port site)
    (z : Piece G H p l u port n site) (hi : i < n) :
    (residual a p l i).out = δ u (site i) - dist a p i 0 := by
  obtain ⟨⟨b,v,w,pb,left,right,best⟩,all⟩ :=
    (δok.rev (site i) u).split z.region (z.exterior i hi) z.origin
  obtain ⟨j,hj,rfl⟩ := z.ports b pb
  change δ u (site i) = v+w at best
  have h := m.good
  have eq := m.numbers i hi
  apply Int.le_antisymm
  · have c := (residual_spec h l i _).mp (Int.le_refl _) j hj
    have e := (δok (port j) (site i)).2 _ left.1.rev
    have f := (z.localDist j hj).2 _ right.1.rev
    rw [contribution,col,eq _ hj] at c
    omega
  · apply (residual_spec h l i _).mpr
    intro k hk
    have low := all (port k) _ _ (z.real _ hk) (δok (port k) (site i)).1.rev
      (z.localDist _ hk).1.rev
    change δ u (site i) ≤ δ (port k) (site i) + (read l k).out at low
    rw [contribution,col,eq _ hk]
    omega

theorem Model.relative (m : Model a p n δ port site) (hi : i < n) (hj : j < p.size) :
    col a p i j = Profiles.relative (fun x y => δ y x) site port i j := by
  rw [col,m.numbers _ hi _ hj,m.numbers _ hi 0 m.good.1]
  rfl

def Close (G : Graph V) (p : Ports) (port : Nat → V) (R : Nat) :=
  ∀ j, j < p.size → ∃ a b, Walk G (port 0) (port j) a ∧ Walk G (port j) (port 0) b ∧
    a ≤ R ∧ b ≤ R

theorem Model.range (m : Model a p n δ port site) (δok : Realizes G δ)
    (small : Close G p port R) (hi : i < n) : Profiles.Bounded (col a p) R p.size i := by
  intro j hj
  rw [m.relative hi hj]
  apply Profiles.by_walks δok.rev site port (m:=p.size) _ j hj
  intro t ht
  obtain ⟨a,b,left,right,ha,hb⟩ := small t ht
  exact ⟨b,a,right.rev,left.rev,hb,ha⟩

variable {v h f : Nat} {is : List Nat}

theorem Model.count (m : Model a p n δ port site) (δok : Realizes G δ)
    (sphere : A.Sphere face v h f) (draw : Drawn G A) (small : Close G p port R)
    (ok : Runs.Covers (col a p) p.size (List.range n) is) :
    is.length ≤ (p.size*Profiles.length R+1)^3 :=
  ok.count (center:=site) (site:=port) sphere δok.rev (draw.rev sphere.toValid)
    (fun _ mi _ hj => m.relative (List.mem_range.mp mi) hj)
    (fun _ mi => m.range δok small (List.mem_range.mp mi))

end Columns
end Diameter
