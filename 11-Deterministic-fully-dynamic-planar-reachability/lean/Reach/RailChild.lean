module
public import Reach.RailUnder

@[expose] public section

/-! Precise child labels and membership of the two-level grouping, including singleton classes that persist through many rounds. -/
namespace Reach.Rails
open Alg Flux Tape Thirds Bracket
variable {V E F X : Type} {p : Ends V E} {d : Ends F E} {r : Dart E → Dart E}
  {u : E → Nat} {v : V → Nat} {j : Dart E → Nat} {L H : List E} {U : List V} {W : List F}
  {N M : Tree Nat} {S : Foil.Sheet} {T : Foil.Tags} {a : Signal V} {x y z : V}
  {e : E} {w : Dart E} {i k n b : Nat}
variable [DecidableEq V] [DecidableEq E] [DecidableEq F]
  {R C : Foil.Sheet} {o : F → F} {h : Base p d r u v j S T L H U W}

def depend (S : Foil.Sheet) (T : Foil.Tags) (k i : Nat) :=
  down (groupOf S (layer S T k) i) (layer S T (k-1))
def children (S : Foil.Sheet) (T : Foil.Tags) (k i : Nat) :=
  if k=0 then [] else depend S T k i

namespace Base
variable (g : Base p d r u v j S T L H U W)
include g
omit [DecidableEq E] in
theorem depends :
    n ∈ depend S T k i ↔ ∃ x, idAt v S T k x = i ∧ idAt v S T (k-1) x = n :=
  down_iff (grouped g.tower.table _ _) g.tower.complete

omit [DecidableEq E] in
theorem dep_key (m : n ∈ depend S T k i) : n ∈ nodes S (layer S T (k-1)) :=
  g.key.mpr (by obtain ⟨x,_,q⟩ := g.depends.mp m; exact ⟨_,q⟩)

omit [DecidableEq E] in
theorem dep_equal (m : n ∈ depend S T k i) :
    groupOf (groupOf S (layer S T k) i).reverse (layer S T (k-1)) n =
      groupOf S (layer S T (k-1)) n := by
  obtain ⟨x,l,r⟩ := g.depends.mp m
  exact subgroup g.tower.table (coarser g.tower k) l r

omit [DecidableEq E] in
theorem dependency (m : n ∈ depend S T k i) (t : idAt v S T (k-1) x = n) :
    idAt v S T k x = i := by
  obtain ⟨y,l,r⟩ := g.depends.mp m
  exact ((coarser g.tower k) x y (t.trans r.symm)).trans l

omit [DecidableEq E] in
theorem unique_parent {z : Nat} (m : n ∈ depend S T k i) (l : n ∈ depend S T k z) : i = z := by
  obtain ⟨x,a,b⟩ := g.depends.mp m
  exact a.symm.trans (g.dependency l b)

omit [DecidableEq E] in
theorem two (m : i ∈ nodes S (layer S T k)) :
    (depend S T k i).length ≤ 2 := by
  obtain ⟨x,rfl⟩ := g.key.mp m
  suffices ∃ l : List Nat, l.length ≤ 2 ∧ depend S T k (idAt v S T k x) ⊆ l by
    obtain ⟨l,n,q⟩ := this; exact Nat.le_trans (Same.smaller (node_nd _ _) q) n
  cases k with
  | zero =>
    refine ⟨[idAt v S T 0 x],by simp,?_⟩
    intro i t
    obtain ⟨y,s,rfl⟩ := g.depends.mp t
    exact List.mem_singleton.mpr s
  | succ k =>
    rcases g.tower.split k x with e|⟨y,h⟩
    · refine ⟨[idAt v S T k x],by simp,?_⟩
      intro i t
      obtain ⟨z,s,rfl⟩ := g.depends.mp t
      exact List.mem_singleton.mpr (node_iff.mp (e ▸ (node_iff.mpr s)))
    refine ⟨[idAt v S T k (y false),idAt v S T k (y true)],by simp,?_⟩
    intro i t
    obtain ⟨z,s,rfl⟩ := g.depends.mp t
    obtain ⟨b,q⟩ := (h.either z).mp (node_iff.mpr s)
    have e := node_iff.mp q
    cases b
    · exact List.mem_cons.mpr (.inl e)
    exact .tail _ (List.mem_singleton.mpr e)
end Base

end Reach.Rails
