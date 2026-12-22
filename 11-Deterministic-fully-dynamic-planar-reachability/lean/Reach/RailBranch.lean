module
public import Reach.RailChild

@[expose] public section

/-! The actual child list partitions the physical area. An edge remains for the parent exactly when no child contains it. -/
namespace Reach.Rails
open Alg Flux Tape Thirds Bracket
variable {V E F X : Type} {p : Ends V E} {d : Ends F E} {r : Dart E → Dart E}
  {u : E → Nat} {v : V → Nat} {j : Dart E → Nat} {L H : List E} {U : List V} {W : List F}
  {N M : Tree Nat} {S : Foil.Sheet} {T : Foil.Tags} {a : Signal V} {x y z : V}
  {e : E} {w : Dart E} {i k n b : Nat}

def cell (v : V → Nat) (S : Foil.Sheet) (T : Foil.Tags) (k i : Nat) :=
  block v (layer S T k) i
noncomputable def areaOf (p : Ends V E) (v : V → Nat) (j : Dart E → Nat)
    (S : Foil.Sheet) (T : Foil.Tags) (k i : Nat) :=
  zone p v j (cell v S T k i)
abbrev Child (S T k i) := {x : Nat // x ∈ children S T k i}
noncomputable def small (p : Ends V E) (v : V → Nat) (j : Dart E → Nat)
    (S : Foil.Sheet) (T : Foil.Tags) (k i : Nat) (x : Child S T k i) :=
  areaOf p v j S T (k-1) x.val
def extra (p : Ends V E) (v : V → Nat) (j : Dart E → Nat)
    (S : Foil.Sheet) (T : Foil.Tags) (k i : Nat) :=
  Weld.saved (graph p v j) (areaOf p v j S T k i) (small p v j S T k i)

theorem at_cell : cell v S T k i x = true ↔ idAt v S T k x = i := decide_eq_true_iff
theorem child_dep (m : n ∈ children S T k i) : n ∈ depend S T k i := by
  unfold children at m; split at m
  · contradiction
  exact m
theorem few_children (u : (depend S T k i).length ≤ 2) :
    (children S T k i).length ≤ 2 := by unfold children; split <;> simp_all

variable [DecidableEq V] [DecidableEq F] {t : Rail E}
namespace Base
variable (g : Base p d r u v j S T L H U W)
include g

theorem partition (k i : Nat) :
    Weld.Partition (areaOf p v j S T k i) (small p v j S T k i) := by
  apply part (A:=fun c : Child S T k i => cell v S T (k-1) c.val)
    g.tower.table.vertex g.tower.table.name
  · exact fun b _ m => at_cell.mpr (g.dependency (child_dep b.property) (at_cell.mp m))
  exact fun _ _ _ m n => Subtype.ext ((at_cell.mp m).symm.trans (at_cell.mp n))

theorem extra_iff :
    extra p v j S T k i t ↔
    keep p v j (cell v S T k i) t = true ∧
      (k = 0 ∨ ∀ n, keep p v j (cell v S T (k-1) n) t = false) := by
  constructor
  · rintro ⟨l,h⟩
    refine ⟨l,?_⟩
    by_cases e : k=0
    · exact .inl e
    right
    intro n
    cases m : keep p v j (cell v S T (k-1) n) t
    · rfl
    rw [kept g.tower.table.vertex g.tower.table.name] at m
    change keep p v j _ _ = true at l
    rw [kept g.tower.table.vertex g.tower.table.name] at l
    let x := owner p (Thirds.ends p t).1
    have y : n ∈ children S T k i := by
      rw [children,ite_eq_right e]
      exact g.depends.mpr ⟨x,at_cell.mp (Bool.and_eq_true_iff.mp l).1,
        at_cell.mp (Bool.and_eq_true_iff.mp m).1⟩
    have z : keep p v j (cell v S T (k-1) n) t = false := h ⟨n,y⟩
    rw [kept g.tower.table.vertex g.tower.table.name,m] at z
    contradiction
  rintro ⟨l,r⟩
  refine ⟨l,fun x => ?_⟩
  rcases r with e|r
  · exact False.elim (by have := x.property; simp [children,e] at this)
  exact r x.val

end Base

end Reach.Rails
