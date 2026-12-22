module
public import Reach.RailRead

@[expose] public section

/-! Persistent lower levels of the phase-initial archive. -/
namespace Reach.Rails
open Alg Bracket
noncomputable section
variable {S : Foil.Sheet} {T : Foil.Tags} {k i m n R h a b : Nat} {f : Flux.Signal Nat}

abbrev Bank := Tree (Tree Sweeps.Mesh)

def bankRow (S T f k) := keyed (ids S T k) (build S T f k)
def bank (S T f d) := keyed (List.range d) (bankRow S T f)
def bankGet (A : Bank) (k i : Nat) :=
  (((A.get k).getD .tip).get i).getD empty

theorem bank_step (S T f k) :
    bank S T f (k+1) = (bank S T f k).set k (some (bankRow S T f k)) := by
  simp [bank,keyed,table,List.range_succ,List.foldl_append,Tree.save]

theorem bank_read {d : Nat} (f : Flux.Signal Nat) (u : k < d) (l : present S T k i) :
    bankGet (bank S T f d) k i = build S T f k i := by
  have h : (bank S T f d).get k = some (bankRow S T f k) :=
    key_read (List.mem_range.mpr u)
  have q : (bankRow S T f k).get i = some (build S T f k i) := key_read l
  rw [bankGet,h,Option.getD_some,q,Option.getD_some]

theorem child_lt {z : Nat} (m : z ∈ children S T k i) : k-1 < k := by
  have : k ≠ 0 := by rintro rfl; simp [children] at m
  omega

end
end Reach.Rails
