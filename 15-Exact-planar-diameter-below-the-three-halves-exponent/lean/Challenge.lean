module

public import Std

@[expose] public section

/-!
# Exact diameter in sub-three-halves time

A connected simple graph is given by its rotation system on the sphere.
Each edge has two opposite darts. Each dart costs a nonnegative integer,
possibly different in reverse. The upper bound W obeys W^512 ≤ n.
Unit costs may use W = 1. The algorithm receives five materialized
columns and their dimensions, with no procedures supplied by the input.

The second theorem allows signed lengths of absolute value at most n²
and absent directions encoded by n³+1. Its precise promise is Directed
below. The same condition W^512 ≤ n applies throughout.
In the finite case, some positive integer s divides all metric
triangle slacks. Summed over darts, the two-way distances between
endpoints total at most 12nsW. No distances or unit are supplied.
An unreachable ordered pair produces the tag −1 and an empty list.
Otherwise the program returns the exact diameter and the vector of
outgoing eccentricities.

The third theorem allows a list of spacing changes on bands of
finite distances. The round-trip promise then applies to the
resulting values. The original costs and infinity convention
are as in the second theorem.

The fourth theorem gives a vertex o and integers P,b. It allows
slacks with last vertex o to be within b of multiples of P. Two
associated tables have bounds after division by separate common
units. The only extra input consists of o, P and b.

The fifth theorem supplies a second column of dart costs, the core,
and a short list of vertices. Any number of directions incident
to those vertices can be added or shortened in g. For finite diameter in g, the core is required
to be strongly connected. The signed metric promise is on the core.

Time counts the primitives of the exact arithmetic machine below.
Each program takes O(n^(3/2 - 1/6784)). The bound improves to
O(n^(3/2 - 1/3328)) when W^1024 ≤ n and O(n^(3/2 - 1/2176))
when W^6336 ≤ n.
-/

namespace Diameter

/-- A directed edge relation indexed by signed length. -/
abbrev Graph (V : Type) := V → V → Int → Prop

/-- A finite directed walk and its total cost, including the empty walk. -/
inductive Walk {V : Type} (G : Graph V) : V → V → Int → Prop
  | nil (v : V) : Walk G v v 0
  | step {u v w : V} {c d : Int} : G u v c → Walk G v w d → Walk G u w (c + d)

/-- A finite distance is attained and lower-bounds every walk. -/
def Shortest {V : Type} (G : Graph V) (u v : V) (d : Int) : Prop :=
  Walk G u v d ∧ ∀ c, Walk G u v c → d ≤ c

/-- An infinite answer means there is an unreachable ordered pair.
A finite diameter bounds every shortest distance and is attained. -/
def IsDiameter {V : Type} (G : Graph V) : Option Int → Prop
  | none => ∃ u v, ∀ d, ¬ Walk G u v d
  | some D => (∀ u v, ∃ d, Walk G u v d ∧ d ≤ D) ∧ (∃ u v, Shortest G u v D)

end Diameter

/-! A star is a cycle of the rotation. Faces are the cycles of
rotation after reversal. Connectivity and Euler's equality specify
the sphere, including faces with repeated vertices. -/

namespace Planar.Target

inductive Along {α : Type} (next : α → α) (x : α) : α → Prop
  | refl : Along next x x
  | more {y} : Along next x y → Along next x (next y)

end Planar.Target

namespace Planar.QCircuit
open Planar.Target

variable {D V F : Type}

/-- Fibres are precisely the cycles of a permutation. We also require
    each label to be represented, including any degree-one vertex. -/
structure Orbits (f : D → D) (a : D → V) : Prop where
  full : ∀ v, ∃ d, a d = v
  iff : ∀ x y, a x = a y ↔ Along f x y

structure Layout (V D : Type) where
  vertex : D → V
  rev : D → D
  rot : D → D

namespace Layout

def next (A : Layout V D) (d : D) := A.rot (A.rev d)

def Linked (A : Layout V D) :=
  ∀ p : V → Prop, (∀ d, p (A.vertex d) → p (A.vertex (A.rev d))) →
    ∀ x y, p x → p y

structure Valid (A : Layout V D) (face : D → F) : Prop where
  dual : ∀ d, A.rev (A.rev d) = d
  different : ∀ d, A.rev d ≠ d
  stars : Orbits A.rot A.vertex
  regions : Orbits A.next face
  link : A.Linked

def Simple (A : Layout V D) :=
  (∀ d, A.vertex d ≠ A.vertex (A.rev d)) ∧
  ∀ d e, A.vertex d = A.vertex e → A.vertex (A.rev d) = A.vertex (A.rev e) → d = e

end Layout
end Planar.QCircuit

namespace Diameter

open Planar.QCircuit

abbrev Analysis.exponent : Nat := 6336
abbrev Analysis.medium : Nat := 1024
abbrev Analysis.wider : Nat := 512

/-- Deterministic worst-case guarantees for one execution.
The inequalities use integer powers to specify the exponents exactly. -/
def Within (n W C t : Nat) : Prop :=
  t^6784 ≤ C*n^10175 ∧
  (W^Analysis.medium ≤ n → t^3328 ≤ C*n^4991) ∧
  (W^Analysis.exponent ≤ n → t^2176 ≤ C*n^3263)

structure Instance (n h f : Nat) where
  map : Layout (Fin n) (Fin h)
  face : Fin h → Fin f
  cost : Fin h → Int
  ceiling : Nat

namespace Instance

variable {n h f : Nat} (g : Instance n h f)

def graph : Graph (Fin n) := fun x y c =>
  ∃ d, g.map.vertex (g.map.rev d) = x ∧ g.map.vertex d = y ∧ g.cost d = c

structure Legal : Prop where
  simple : g.map.Simple
  embedding : h = 0 → n = 1 ∧ f = 1
  sphere : 0 < h → g.map.Valid g.face
  euler : 2*(n+f) = h+4
  bounds : ∀ d, 0 ≤ g.cost d ∧ g.cost d ≤ (g.ceiling : Int)
  small : g.ceiling^Analysis.wider ≤ n

end Instance
end Diameter

/-!
# Signed input and the convention for an infinite diameter
-/

namespace Diameter

/-- The largest distance from one specified source is attained. -/
def IsEccentricity {X : Type} (H : Graph X) (x : X) (d : Int) :=
  (∀ y, ∃ c, Walk H x y c ∧ c ≤ d) ∧ ∃ y, Shortest H x y d

/-- A negative tag and empty list report infinity. Otherwise the list
contains every outgoing eccentricity in vertex order. -/
def IsReport {n : Nat} (H : Graph (Fin n)) (d : Int) (xs : List Int) :=
  (d = -1 ∧ xs = [] ∧ IsDiameter H none) ∨
  (0 ≤ d ∧ IsDiameter H (some d) ∧
    ∃ e : Fin n → Int, xs = List.ofFn e ∧ ∀ x, IsEccentricity H x (e x))

namespace Instance

variable {n h f : Nat} (g : Instance n h f)

/-- A reserved length outside the genuine input range. -/
def absent (n : Nat) := n*(n*n)+1

def arcs : Graph (Fin n) := fun x y c =>
  ∃ d, g.cost d ≠ (absent n : Int) ∧
    g.map.vertex (g.map.rev d) = x ∧ g.map.vertex d = y ∧ g.cost d = c

/-- The connected simple support may have either direction missing.
For finite diameter, a common unit divides all metric triangle slacks.
The sum of endpoint round trips over all darts is at most 12 n W
in those units. No unit, walks or potentials are supplied. -/
structure Directed : Prop where
  simple : g.map.Simple
  embedding : h = 0 → n = 1 ∧ f = 1
  sphere : 0 < h → g.map.Valid g.face
  euler : 2*(n+f) = h+4
  bounds : ∀ d, g.cost d = (absent n : Int) ∨ (g.cost d).natAbs ≤ n*n
  small : g.ceiling^Analysis.wider ≤ n
  safe : ∀ x c, Walk g.arcs x x c → 0 ≤ c
  trips : (∀ x y, ∃ c, Walk g.arcs x y c) →
    ∃ δ : Fin n → Fin n → Int, (∀ x y, Shortest g.arcs x y (δ x y)) ∧
      ∃ s : Nat, 0 < s ∧
        (∀ x y z a b c, Shortest g.arcs x y a → Shortest g.arcs y z b →
          Shortest g.arcs x z c → (s : Int) ∣ a+b-c) ∧
        (List.ofFn (fun d : Fin h =>
          (δ (g.map.vertex (g.map.rev d)) (g.map.vertex d) +
            δ (g.map.vertex d) (g.map.vertex (g.map.rev d))).toNat)).sum ≤
          12*n*g.ceiling*s

end Instance
end Diameter

/-!
# A list of changes of scale

A triple (p,r,b) narrows the spacing p to r, leaving an offset
between −b and b unchanged. Only shortest distances have to lie
in the indicated intervals. The empty list leaves every value fixed.
-/

namespace Diameter

abbrev Scales := List (Int × Int × Int)

def Aligned : Scales → Int → Int → Prop
  | [], x, y => x = y
  | (p,r,b)::ss, x, y => ∃ k e : Int, -b ≤ e ∧ e ≤ b ∧
      x = p*k+e ∧ Aligned ss (r*k+e) y

namespace Instance

variable {n h f : Nat} (g : Instance n h f)

/-- At most logarithmically many triples are supplied. When the
diameter is finite, narrowing all distances as specified must give
a table satisfying the divisibility and round-trip bounds. Neither
table nor the divisor is supplied. -/
structure Banded (ss : Scales) : Prop where
  simple : g.map.Simple
  embedding : h = 0 → n = 1 ∧ f = 1
  sphere : 0 < h → g.map.Valid g.face
  euler : 2*(n+f) = h+4
  bounds : ∀ d, g.cost d = (absent n : Int) ∨ (g.cost d).natAbs ≤ n*n
  small : g.ceiling^Analysis.wider ≤ n
  safe : ∀ x c, Walk g.arcs x x c → 0 ≤ c
  count : ss.length ≤ n.log2+1
  scales : ∀ t ∈ ss, 0 ≤ t.2.2 ∧ 3*t.2.2 < t.2.1 ∧ t.2.1 ≤ t.1 ∧
    t.1 ≤ (↑(n*(n*n)) : Int)
  trips : (∀ x y, ∃ c, Walk g.arcs x y c) →
    ∃ δ σ : Fin n → Fin n → Int,
      (∀ x y, Shortest g.arcs x y (δ x y)) ∧
      (∀ x y, Aligned ss (δ x y) (σ x y)) ∧
      ∃ s : Nat, 0 < s ∧
        (∀ x y z, (s : Int) ∣ σ x y+σ y z-σ x z) ∧
        (List.ofFn (fun d : Fin h =>
          (σ (g.map.vertex (g.map.rev d)) (g.map.vertex d) +
            σ (g.map.vertex d) (g.map.vertex (g.map.rev d))).toNat)).sum ≤
          12*n*g.ceiling*s

end Instance
end Diameter

/-!
# Approximate multiples after changing the vertex potentials
-/

namespace Diameter.Instance

variable {n h f : Nat} (g : Instance n h f)

/-- A total length bound after division by some exact common unit
of the endpoint values on all darts of the underlying support. -/
def Mean (D : Fin n → Fin n → Int) :=
  let v := fun d => (D (g.map.vertex (g.map.rev d)) (g.map.vertex d)).toNat
  ∃ s : Nat, 0 < s ∧ (∀ d, s ∣ v d) ∧
    (List.ofFn v).sum ≤ 12*n*g.ceiling*s

/-- Given a vertex o, a spacing P and a tolerance b, the reduced
distances to be approximated are the triangle slacks with last
vertex o. The promises on the two tables apply only for finite
diameter. No table, potentials or divisors are supplied. -/
structure Phased (o : Fin n) (P b : Nat) : Prop where
  simple : g.map.Simple
  embedding : h = 0 → n = 1 ∧ f = 1
  sphere : 0 < h → g.map.Valid g.face
  euler : 2*(n+f) = h+4
  bounds : ∀ d, g.cost d = (absent n : Int) ∨ (g.cost d).natAbs ≤ n*n
  small : g.ceiling^Analysis.wider ≤ n
  safe : ∀ x c, Walk g.arcs x x c → 0 ≤ c
  spacing : 3*b < P ∧ P ≤ n*(n*n)
  trips : (∀ x y, ∃ c, Walk g.arcs x y c) →
    ∃ δ K E : Fin n → Fin n → Int,
      (∀ x y, Shortest g.arcs x y (δ x y)) ∧
      (∀ x y, δ x y+δ y o-δ x o = (P : Int)*K x y+E x y ∧
        -(b : Int) ≤ E x y ∧ E x y ≤ (b : Int)) ∧
      g.Mean (fun x y => (P : Int)*K x y) ∧
      g.Mean (fun x y => (3*(b : Int)+1)*K x y+E x y)

end Diameter.Instance

/-!
# A supplied core on the same spherical support
-/

namespace Diameter.Instance

variable {n h f : Nat} (g : Instance n h f)

/-- The second cost column may omit directions that exist in g. -/
def core (w : Fin h → Int) := {g with cost := w}

/-- The core has the signed round-trip promise. In g any number
of directions incident to vertices in os may be added or shortened. Lengths may still
be negative, provided all closed walks have nonnegative cost.
For finite diameter in g the core must be strongly connected.
The length condition permits one vertex for every size and any
fixed number of vertices for all sufficiently large n. -/
structure Starred (os : List (Fin n)) (w : Fin h → Int) : Prop where
  count : ((((2*(n*(n*n))).log2+3)^(os.length-1))^1048576) ≤ n
  base : (g.core w).Directed
  bounds : ∀ d, g.cost d = (absent n : Int) ∨ (g.cost d).natAbs ≤ n*n
  safe : ∀ x c, Walk g.arcs x x c → 0 ≤ c
  incident : ∀ d, g.cost d = w d ∨
    (g.cost d ≤ w d ∧ ∃ o ∈ os, (g.map.vertex (g.map.rev d) = o ∨ g.map.vertex d = o))
  connected : (∀ x y, ∃ c, Walk g.arcs x y c) →
    ∀ x y, ∃ c, Walk (g.core w).arcs x y c

end Diameter.Instance

/-!
# A functional random access machine

The program is fixed finite syntax. The input contains no code.
All components are immutable. Environments use a linked stack, and
access pays for traversing that stack. A closure is a pointer to a
subprogram together with a pointer to its environment. In an activation
the argument is at position zero and the closure itself is at one.
The arithmetic model here is exact integer arithmetic. Sequences support
the usual operations of a persistent random access sequence, including
a range represented by its endpoints. We charge by primitive operations.
-/

namespace Diameter.Machine

inductive Op
  | add | sub | mul | div | rem | max | min | cut | bit | log
  | eq | lt | le | pair | left | right
  | empty | range | cons | join | size | get | take | drop | reverse

inductive Kind
  | nat | int | bit | list | option | sum | prod | record | tagged

inductive Code
  | env
  | slot (i : Nat)
  | lit (x : Int)
  | op (o : Op) (x y : Code)
  | branch (test yes no : Code)
  | bind (rhs body : Code)
  | enter (args body : Code)
  | close (body : Code)
  | apply (fn arg : Code)
  | cases (kind : Kind) (key : Code) (arms : List Code)

inductive Word
  | int (v : Int)
  | pair (x y : Word)
  | seq (vs : List Word)
  | proc (body : Code) (env : Word)

namespace Word

def num : Word → Int
  | .int i => i
  | _ => 0

def nat (v : Word) := v.num.toNat

def list : Word → List Word
  | .seq xs => xs
  | _ => []

def left : Word → Word
  | .pair x _ => x
  | _ => .int 0

def right : Word → Word
  | .pair _ y => y
  | _ => .int 0

def atPos (v : Word) : Nat → Word
  | 0 => v.left
  | i+1 => v.right.atPos i

def number (i : Nat) := int i

def bit (b : Bool) := int (if b then 1 else 0)

end Word

/-- Decode one constructor. The second component is a tuple of fields.
The general tagged case reads the tag and the payload of a pair. -/
def Kind.opening (w : Word) : Kind → Nat × Word
  | .nat => (if w.nat = 0 then 0 else 1, .pair (.number (w.nat-1)) (.int 0))
  | .int => (if w.num < 0 then 1 else 0,
      .pair (.number (if w.num < 0 then w.num.natAbs-1 else w.num.natAbs)) (.int 0))
  | .bit => (w.nat, .int 0)
  | .list => (if w.list.isEmpty then 0 else 1,
      .pair (w.list.headD (.int 0)) (.pair (.seq w.list.tail) (.int 0)))
  | .option | .sum => (w.left.nat, .pair w.right (.int 0))
  | .prod => (0, .pair w.left (.pair w.right (.int 0)))
  | .record => (0, w)
  | .tagged => (w.left.nat, w.right)

def Op.act (x y : Word) : Op → Word
  | .add => .int (x.num + y.num)
  | .sub => .int (x.num - y.num)
  | .mul => .int (x.num * y.num)
  | .div => .int (x.num / y.num)
  | .rem => .int (x.num % y.num)
  | .max => .int (Max.max x.num y.num)
  | .min => .int (Min.min x.num y.num)
  | .cut => .number x.nat
  | .bit => .number (1 <<< x.nat)
  | .log => .number x.nat.log2
  | .eq => .bit (decide (x.num = y.num))
  | .lt => .bit (decide (x.num < y.num))
  | .le => .bit (decide (x.num ≤ y.num))
  | .pair => .pair x y
  | .left => x.left
  | .right => x.right
  | .empty => .seq []
  | .range => .seq ((List.range x.nat).map Word.number)
  | .cons => .seq (x :: y.list)
  | .join => .seq (x.list ++ y.list)
  | .size => .number x.list.length
  | .get => x.list[y.nat]?.getD (.int 0)
  | .take => .seq (x.list.take y.nat)
  | .drop => .seq (x.list.drop y.nat)
  | .reverse => .seq x.list.reverse

/-- Big step evaluation with an upper bound on work. Both branches are
present in the syntax. Only the selected branch executes. -/
inductive Runs : Code → Word → Word → Nat → Prop
  | env : Runs .env s s 1
  | slot : Runs (.slot i) s (s.atPos i) (i+1)
  | lit : Runs (.lit i) s (.int i) 1
  | op : Runs p s x a → Runs q s y b → Runs (.op o p q) s (o.act x y) (a+b+1)
  | yes : Runs t s z a → z.num ≠ 0 → Runs p s x b → Runs (.branch t p q) s x (a+b+1)
  | no : Runs t s z a → z.num = 0 → Runs q s x b → Runs (.branch t p q) s x (a+b+1)
  | bind : Runs p s x a → Runs q (.pair x s) y b → Runs (.bind p q) s y (a+b+1)
  | enter : Runs p s x a → Runs q x y b → Runs (.enter p q) s y (a+b+1)
  | close : Runs (.close p) s (.proc p s) 1
  | apply : Runs p s (.proc r e) a → Runs q s x b →
      Runs r (.pair x (.pair (.proc r e) e)) y c → Runs (.apply p q) s y (a+b+c+1)
  | cases : Runs p s z a → arms[(h.opening z).1]? = some q →
      Runs q (.pair (h.opening z).2 s) y b →
      Runs (.cases h p arms) s y (a+b+arms.length+1)
  | more : Runs p s x a → a ≤ b → Runs p s x b

end Diameter.Machine

namespace Diameter.Instance
open Machine

variable {n h f : Nat}

/-- Input order is n, h, f, W followed by head, reverse, rotation,
face and cost, each indexed from zero in dart order. -/
def input (g : Instance n h f) : Word :=
  .pair (.number n) (.pair (.number h) (.pair (.number f) (.pair (.number g.ceiling)
   (.pair (.seq ((List.ofFn g.map.vertex).map (fun x => .number x.val)))
   (.pair (.seq ((List.ofFn g.map.rev).map (fun x => .number x.val)))
   (.pair (.seq ((List.ofFn g.map.rot).map (fun x => .number x.val)))
   (.pair (.seq ((List.ofFn g.face).map (fun x => .number x.val)))
   (.pair (.seq ((List.ofFn g.cost).map Word.int)) (.int 0)))))))))

def triple (t : Int × Int × Int) :=
  Word.pair (.int t.1) (.pair (.int t.2.1) (.int t.2.2))

def bandInput (g : Instance n h f) (ss : Scales) :=
  Word.pair (.seq (ss.map triple)) g.input

/-- Anchor number, period and radius precede the ordinary input. -/
def phaseInput (g : Instance n h f) (o : Fin n) (P B : Nat) :=
  Word.pair (.number o.val) (.pair (.number P) (.pair (.number B) g.input))

/-- The vertex count is followed by the selected vertices, the core
cost column and the remaining fields of the ordinary input. -/
def hubInput (g : Instance n h f) (os : List (Fin n)) (w : Fin h → Int) :=
  Word.pair (.number n) (.pair (.seq (os.map fun x => Word.number x.val))
    (.pair (.seq ((List.ofFn w).map Word.int)) g.input.right))

end Diameter.Instance

namespace Diameter

/-- A single finite program for all sizes, including unit costs. -/
theorem exact_planar_diameter :
    ∃ (p : Machine.Code) (C : Nat), 0 < C ∧
      ∀ {n h f : Nat} (g : Instance n h f), g.Legal →
        ∃ (d : Int) (xs : List Int) (t : Nat),
          Machine.Runs p g.input (.pair (.int d) (.seq (xs.map Machine.Word.int))) t ∧
          IsDiameter g.graph (some d) ∧ IsReport g.graph d xs ∧
          Within n g.ceiling C t := by
  sorry

/-- Darts may be missing or signed under the metric divisibility and
total round-trip promises.
In the finite case the output includes all outgoing eccentricities. -/
theorem signed_planar_diameter :
    ∃ (p : Machine.Code) (C : Nat), 0 < C ∧
      ∀ {n h f : Nat} (g : Instance n h f), g.Directed →
        ∃ (d : Int) (xs : List Int) (t : Nat),
          Machine.Runs p g.input (.pair (.int d) (.seq (xs.map Machine.Word.int))) t ∧
          IsReport g.arcs d xs ∧ Within n g.ceiling C t := by
  sorry

/-- Large integer lengths may also use a supplied list of scale
changes, with a metric promise on the finite case only. -/
theorem banded_planar_diameter :
    ∃ (p : Machine.Code) (C : Nat), 0 < C ∧
      ∀ {n h f : Nat} (g : Instance n h f) (ss : Scales), g.Banded ss →
        ∃ (d : Int) (xs : List Int) (t : Nat),
          Machine.Runs p (g.bandInput ss) (.pair (.int d) (.seq (xs.map Machine.Word.int))) t ∧
          IsReport g.arcs d xs ∧ Within n g.ceiling C t := by
  sorry

/-- The anchor, period and tolerance are supplied. Two derived
tables must have bounded total length in their respective units. -/
theorem phased_planar_diameter :
    ∃ (p : Machine.Code) (C : Nat), 0 < C ∧
      ∀ {n h f : Nat} (g : Instance n h f) (o : Fin n) (P B : Nat), g.Phased o P B →
        ∃ (d : Int) (xs : List Int) (t : Nat),
          Machine.Runs p (g.phaseInput o P B) (.pair (.int d) (.seq (xs.map Machine.Word.int))) t ∧
          IsReport g.arcs d xs ∧ Within n g.ceiling C t := by
  sorry

/-- Any number of directions incident to a vertex in os may be improved relative to
the supplied core column. The round-trip promise applies to the core. -/
theorem hub_planar_diameter :
    ∃ (p : Machine.Code) (C : Nat), 0 < C ∧
      ∀ {n h f : Nat} (g : Instance n h f) (os : List (Fin n)) (w : Fin h → Int), g.Starred os w →
        ∃ (d : Int) (xs : List Int) (t : Nat),
          Machine.Runs p (g.hubInput os w) (.pair (.int d) (.seq (xs.map Machine.Word.int))) t ∧
          IsReport g.arcs d xs ∧ Within n g.ceiling C t := by
  sorry

end Diameter
