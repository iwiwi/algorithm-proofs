module

public import Diameter.Phase.Arithmetic
public import Diameter.Average.Compute

@[expose] public section

/-!
# Realizing the two metrics on the original support

The old graph can omit either or both directions of a support edge.
For the new networks we give every direction a finite length.
-/

namespace Diameter.Phase

open Planar.QCircuit Planar.Credit Meter

open Analysis Multiple Signed Price Average

variable {X Y F : Type} {A : Layout X Y} {face : Y → F} {n h f W : Nat}
    {w : Y → Int} {G : Graph X} {δ Z : X → X → Int} {p : X → Int} {o : X}

/-- Tight triangles give walks in the new metric, including when
an old shortest walk has many changes of region. -/
theorem realize (r : Realizes G δ) (sub : ∀ x y c, G x y c → network A w x y c)
    (self : ∀ x, Z x x = 0)
    (triangle : ∀ x y z, Z x z ≤ Z x y + Z y z)
    (tight : ∀ x y z, δ x z = δ x y + δ y z → Z x z = Z x y + Z y z)
    {u : Y → Int} (arrow : ∀ i, u i = Z (A.End i) (A.vertex i)) :
    Realizes (network A u) Z := by
  have lo {x y c} (q : Walk (network A u) x y c) : Z x y ≤ c := by
    induction q with
    | nil => exact Int.le_of_eq (self _)
    | @step x y z a b e _ ih =>
      have t := triangle x y z
      obtain ⟨i,rfl,rfl,rfl⟩ := e
      rw [arrow]; omega
  have hi {x y c} (q : Walk G x y c) (eq : δ x y = c) :
      Walk (network A u) x y (Z x y) := by
    induction q with
    | nil => rw [self]; exact .nil _
    | @step x y z a b e q ih =>
      have i := (r x y).2 _ (.one e)
      have j := (r y z).2 _ q
      have k := (r x z).2 _ ((r x y).1.append (r y z).1)
      have arc : network A u x y (Z x y) := by
        obtain ⟨m,rfl,rfl,rfl⟩ := sub _ _ _ e
        exact ⟨m,rfl,rfl,arrow m⟩
      rw [tight x y z (by omega)]
      exact .step arc (ih (by omega))
  exact fun x y => ⟨hi (r x y).1 rfl,fun _ q => lo q⟩

def slack (δ : X → X → Int) (p : X → Int) (x y : X) := δ x y+p y-p x

variable {P b : Int} {K L : X → X → Int}

structure Aligned (δ : X → X → Int) (p : X → Int) (P b : Int)
    (K L : X → X → Int) : Prop where
  pos : 0 ≤ b
  gap : 3*b < P
  direct : ∀ x y, slack δ p x y = P*K x y + L x y
  low : ∀ x y, -b ≤ L x y
  high : ∀ x y, L x y ≤ b

def rough (P : Int) (K : X → X → Int) (x y : X) := P*K x y

def short (b : Int) (K L : X → X → Int) (x y : X) :=
  (3*b+1)*K x y + L x y

def edge (A : Layout X Y) (Z : X → X → Int) (i : Y) :=
  (Z (A.End i) (A.vertex i)).toNat

variable (r : Realizes G δ) (toward : ∀ x, Shortest G x o (p x))
    (t : Aligned δ p P b K L)

include r t

theorem triangles (x y z : X) :
    rough P K x z ≤ rough P K x y + rough P K y z ∧
    short b K L x z ≤ short b K L x y + short b K L y z ∧
    (δ x z = δ x y + δ y z →
      rough P K x z = rough P K x y + rough P K y z ∧
      short b K L x z = short b K L x y + short b K L y z) := by
  have a := t.direct x z
  have c := t.direct x y
  have e := t.direct y z
  unfold slack at *
  have f := (r x z).2 _ ((r x y).1.append (r y z).1)
  have g := tri t.pos t.gap (t.low x z) (t.high x z) (t.low x y)
    (t.high x y) (t.low y z) (t.high y z)
    (k₁:=K x z) (k₂:=K x y) (k₃:=K y z) (by omega)
  exact ⟨g.1,g.2.1,fun _ => g.2.2 (by omega)⟩

theorem diagonal (x : X) : rough P K x x = 0 ∧ short b K L x x = 0 := by
  have g := (triangles r t x x x).2.2 (by rw [r.self];rfl)
  omega

include toward

theorem limit (I : Index X n) (e : Reduction A w G (universal n) n) (x y : X) :
    0 ≤ slack δ p x y ∧ slack δ p x y ≤ (universal n : Int) ∧
    (0 ≤ rough P K x y ∧ rough P K x y ≤ slack δ p x y+b) ∧
    (0 ≤ short b K L x y ∧ short b K L x y ≤ slack δ p x y) := by
  have u := (exact_price toward).walk (r x y).1
  have v := (exact_price toward).walk (r y x).1
  have bd (i j : X) : δ i j ≤ (↑(n*(n*n)) : Int) := by
    obtain ⟨_,q,l⟩ := (r i j).1.bounded I e.small
    exact Int.le_trans ((r i j).2 _ q) l
  have := bd x y
  have := bd y x
  have lo : 0 ≤ slack δ p x y := by unfold slack; omega
  refine ⟨lo,?_,contract t.pos t.gap lo (t.direct x y) (t.low x y) (t.high x y)⟩
  unfold slack universal
  omega

theorem networks (I : Index X n) (e : Reduction A w G (universal n) n) :
    Realizes (reduced A (edge A (rough P K))) (rough P K) ∧
    Realizes (reduced A (edge A (short b K L))) (short b K L) := by
  have g := limit r toward t I e
  constructor
  · exact realize r e.sub (fun i => (diagonal r t i).1)
      (fun i j k => (triangles r t i j k).1)
      (fun i j k l => ((triangles r t i j k).2.2 l).1)
      (fun i => Int.toNat_of_nonneg (g (A.End i) (A.vertex i)).2.2.1.1)
  exact realize r e.sub (fun i => (diagonal r t i).2)
    (fun i j k => (triangles r t i j k).2.1)
    (fun i j k l => ((triangles r t i j k).2.2 l).2)
    (fun i => Int.toNat_of_nonneg (g (A.End i) (A.vertex i)).2.2.2.1)

end Diameter.Phase
