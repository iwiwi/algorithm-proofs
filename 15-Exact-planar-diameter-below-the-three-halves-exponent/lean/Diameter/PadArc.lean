module

public import Diameter.RingCosts

@[expose] public section

namespace Diameter

open Planar.QCircuit

variable {V D X Y : Type} {A : Layout V D} {G : Layout X Y}
  {w : D → Int} {o : Origin G} {W : Nat}

structure Graded (o : Origin G) (W : Nat) (height : X → Nat) : Prop where
  real : ∀ x, o.point x → height x = 0
  rise : ∀ y, height (G.End y) ≤ height (G.vertex y)+1
  small : ∀ y, o.arc y → o.w y ≤ (W : Int)
  cap : ∀ y, o.w y ≤ (3*(height (G.vertex y)+height (G.End y)+1)*W : Nat)

structure Preserves (A : Layout V D) (w : D → Int) (o : Origin G)
    (lift : V → o.Point) (back : o.Point → V) : Prop where
  left : ∀ v, back (lift v) = v
  right : ∀ z, lift (back z) = z
  arcs : ∀ x y c, Multiple.network A w x y c ↔ o.original (lift x) (lift y) c

namespace Preserves

variable {l : V → o.Point} {b : o.Point → V}

theorem walks (p : Preserves A w o l b) (x y c) :
    Walk (Multiple.network A w) x y c ↔ Walk o.original (l x) (l y) c :=
  renumber (fun x y e => by rw [←p.left x,←p.left y,e]) p.arcs (fun _ _ _ _ => ⟨_,p.right _⟩)

theorem dist (p : Preserves A w o l b) (x y c) :
    Shortest (Multiple.network A w) x y c ↔ Shortest o.original (l x) (l y) c :=
  renumber_dist p.walks

theorem reaches (p : Preserves A w o l b) (q : Reaches (Multiple.network A w)) :
    Reaches o.original := by
  intro x y
  obtain ⟨c,e⟩ := q (b x) (b y)
  have t := (p.walks ..).mp e
  rw [p.right,p.right] at t
  exact ⟨_,t⟩

end Preserves

namespace Padding.Boundary

open Sides Sides.Side CycleRanks

variable {F : Type} {h : Nat} {face : D → F}
  (C : Chart A.next face h) (pre : Place C → Place C)
  (q : (bands C pre).Sound A) (S : A.Valid face) (u : A.Loopless)

abbrev Inc := Dart D (Ring C.len)

def map := (q.join S u).map

def isPoint : Vertex C → Bool
  | .inl _ => true
  | .inr _ => false

def oldArc : Inc C → Option D
  | (_,.two) => none
  | (_,.three) => none
  | (.inl (.inl d),.one) => some d
  | _ => none

def native (d : D) : Inc C := (.inl (.inl d),.one)

theorem old_iff (y : Inc C) (d : D) : oldArc C y = some d ↔ y = native C d := by
  rcases y with ⟨(e|r)|a,i⟩ <;> cases i <;> simp [oldArc,native]

theorem pair_old (y : Inc C) :
    (oldArc C (Bands.pair A (bands C pre) y)).isSome = (oldArc C y).isSome := by
  rcases y with ⟨(e|r)|a,i⟩ <;> cases i <;>
    simp only [Bands.pair,Bands.middle,Bands.lastSide] <;> try rfl
  all_goals split <;> rfl

def price (w : D → Int) (W : Nat) (y : Inc C) : Int :=
  match oldArc C y with
  | some d => w d
  | none => (unitCost C (Bands.head A (bands C pre) y)
      (Bands.head A (bands C pre) (Sides.advance y))*W : Nat)

def origin (W : Nat) (w : D → Int) (lo : ∀ d, 0 ≤ w d) : Origin (map C pre q S u) where
  point := isPoint C
  arc y := (oldArc C y).isSome
  w := price C pre w W
  pos y := by
    rw [price]
    split
    · exact lo _
    exact Int.natCast_nonneg _
  head y e := by
    obtain ⟨d,p⟩ := Option.isSome_iff_exists.mp e
    rw [(old_iff ..).mp p]
    rfl
  flip := pair_old C pre

variable (W : Nat) (w : D → Int) (lo : ∀ d, 0 ≤ w d)

def original (x : V) : (origin C pre q S u W w lo).Point := ⟨.inl x,rfl⟩

def project (z : (origin C pre q S u W w lo).Point) := rep C z.val

theorem back (z : (origin C pre q S u W w lo).Point) :
    original C pre q S u W w lo (project C pre q S u W w lo z) = z := by
  obtain ⟨x|y,m⟩ := z
  · rfl
  contradiction

theorem preserves : Preserves A w (origin C pre q S u W w lo)
    (original C pre q S u W w lo) (project C pre q S u W w lo) := by
  refine ⟨fun _ => rfl,fun x => back C pre q S u W w lo x,?_⟩
  intro x y c
  constructor
  · rintro ⟨d,rfl,rfl,rfl⟩
    exact ⟨native C d,rfl,trivial,rfl,rfl,rfl⟩
  rintro ⟨z,p,_,a,b,e⟩
  obtain ⟨d,m⟩ := Option.isSome_iff_exists.mp p
  obtain rfl := (old_iff ..).mp m
  exact ⟨d,Sum.inl.inj a,Sum.inl.inj b,e⟩

end Padding.Boundary
end Diameter
