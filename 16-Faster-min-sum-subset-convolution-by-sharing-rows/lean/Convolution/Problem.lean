module

public import Convolution.Ops

@[expose] public section
set_option autoImplicit false

namespace MSSC

/-- A subset is its membership vector in coordinate order. -/
abbrev Mask := List Bool

/-- A finite explicit table with default zero at invalid keys. -/
abbrev Table := Mask → Int

/-- One record per subset, including the empty set. The magnitude bound is strict. -/
structure Input where
  n : Nat
  b : Nat
  f : Table
  g : Table
  smallF : ∀ a, (f a).natAbs < 2^b
  smallG : ∀ a, (g a).natAbs < 2^b
  offF : ∀ a : Mask, a.length ≠ n → f a = 0
  offG : ∀ a : Mask, a.length ≠ n → g a = 0

/-- A flat array in lexicographic order, false before true. -/
def encode (n : Nat) (f : Table) := (draws [false,true] n).map f

/-- The flat machine representation of the table. -/
def flat (n : Nat) (f : Table) := Datum.store ((encode n f).map Datum.signed)

/-- The entire machine input, including both flat arrays. -/
def Input.memory (x : Input) : Datum :=
  .pair (.num x.n) (.pair (.num x.b) (.pair (flat x.n x.f) (flat x.n x.g)))

/-- The same records before conversion to machine values. -/
def Input.raw (x : Input) := (x.n, x.b, encode x.n x.f, encode x.n x.g)

/-- Internal dictionaries after conversion. -/
def Input.data (x : Input) := (x.n, x.b, x.f, x.g)

/-- The sum of the two size parameters, excluding exponential table lengths. -/
def Input.size (x : Input) := x.n + x.b

/-- Additional allowance for reading and writing sequential bit strings. -/
def Input.ioCost (x : Input) := 2^x.n * (x.size + 2)^3

/-- `Cut a b s` holds exactly for disjoint a and b with union s. -/
inductive Cut : Mask → Mask → Mask → Prop
  | nil : Cut [] [] []
  | outside {a b s} : Cut a b s → Cut (false::a) (false::b) (false::s)
  | left {a b s} : Cut a b s → Cut (true::a) (false::b) (true::s)
  | right {a b s} : Cut a b s → Cut (false::a) (true::b) (true::s)

/-- The output is a table of attained minima over all submasks. -/
def Exact (x : Input) (h : Table) :=
  (∀ s : Mask, s.length ≠ x.n → h s = 0) ∧
  ∀ s : Mask, s.length = x.n →
    (∃ a b, Cut a b s ∧ h s = x.f a + x.g b) ∧
    ∀ a b, Cut a b s → h s ≤ x.f a + x.g b

/-- A strict improvement on base 2.9, expressed entirely with integers. -/
def rate (n : Nat) := 280873497 ^ n / 100000000 ^ n

/-- Simultaneous peak storage base for the fastest schedule. -/
def peakRate (n : Nat) := 257998897 ^ n / 100000000 ^ n

/-- Analysis parameter, independent of the instructions. -/
def pace (n : Nat) := rate n / peakRate n

end MSSC
