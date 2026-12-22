module
public import Reach.RailSum

@[expose] public section

/-! Existential witnesses for actual numerical sheets. The program takes only the rows, the computed marks and scalar parameters. -/
namespace Reach.Rails
open Alg Flux Tape Thirds Bracket
variable {V E F X : Type} {p : Ends V E} {d : Ends F E} {r : Dart E → Dart E}
  {u : E → Nat} {v : V → Nat} {j : Dart E → Nat} {L H : List E} {U : List V} {W : List F}
  {N M : Tree Nat} {S : Foil.Sheet} {T : Foil.Tags} {a : Signal V} {x y z : V}
  {e : E} {w : Dart E} {i k n b : Nat}

structure World (S : Foil.Sheet) (T : Foil.Tags) (R : Nat) where
  V : Type
  E : Type
  F : Type
  [dv : DecidableEq V]
  [de : DecidableEq E]
  [df : DecidableEq F]
  p : Ends V E
  d : Ends F E
  r : Dart E → Dart E
  u : E → Nat
  v : V → Nat
  j : Dart E → Nat
  L : List E
  H : List E
  U : List V
  W : List F
  g : Base p d r u v j S T L H U W
  nd : S.Nodup
  pos : 0 < R
  pl : Foil.Planted p L u T R S.length

attribute [instance] World.dv World.de World.df

abbrev Ready (S T R) := Nonempty (World S T R)

variable {R : Nat}
namespace Ready
variable (cert : Ready S T R)
include cert

theorem sound (k) : LevelOK S T k := (Classical.choice cert).g.sound k

theorem canonical (h : present S T k i) (f) : Verified S T f k i := (Classical.choice cert).g.verified h f

theorem fit (h : present S T k i) : Weld.width (page S T k i) ≤ border S T k i :=
  (Classical.choice cert).g.width_le h

theorem borders (h : present S T k i) : border S T k i ≤ mass S T k i + baseFee R :=
  (Classical.choice cert).g.cut_charge (Classical.choice cert).nd (Classical.choice cert).pl h

theorem charges (k : Nat) {A : List Nat} (q : A.Nodup) :
    (A.map (mass S T k)).sum ≤ available S R :=
  mass_sum_div (Classical.choice cert).g.tower.table (Classical.choice cert).nd (Classical.choice cert).pl (Classical.choice cert).pos k q

theorem small (h : present S T k i) : (children S T k i).length ≤ 2 :=
  few_children ((Classical.choice cert).g.two h)

theorem valid (m : n ∈ children S T k i) : present S T (k-1) n :=
  (Classical.choice cert).g.dep_key (child_dep m)

theorem below (m : n ∈ children S T k i) : mass S T (k-1) n ≤ mass S T k i :=
  (Classical.choice cert).g.mass_parent (Classical.choice cert).nd (child_dep m)

theorem smaller (m : n ∈ children S T k i) : volume S T (k-1) n ≤ volume S T k i :=
  (Classical.choice cert).g.len_parent (Classical.choice cert).nd (child_dep m)

theorem fee (h : present S T k i) {w : Nat}
    (t : ∀ x ∈ children S T k i, border S T (k-1) x ≤ w) :
    (record S T k i).2.1.length ≤ 12 + 2*w :=
  (Classical.choice cert).g.own_charge (Classical.choice cert).nd h t

theorem leaf (h : present S T 0 i) : volume S T 0 i ≤ 6 :=
  (Classical.choice cert).g.leaf_size (Classical.choice cert).nd h

end Ready

end Reach.Rails
