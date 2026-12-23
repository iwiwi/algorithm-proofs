module

public import Diameter.Tables

@[expose] public section

/-!
# Scanning a list of metered applications

The work component is an observation of the same evaluation.
Concatenation charges the lengths of all the left operands.
-/

namespace Diameter.Meter

open Planar.Credit Planar.QCircuit

variable {X Y : Type} {xs : List X} {y : Y} {p q : Nat}

def batch (xs : List X) (f : X → Meter Y) : Meter (List Y) :=
  ⟨xs.map (fun x => (f x).out),1+total (fun x => 2+(f x).work) xs⟩

theorem batch_length (f : X → Meter Y) : (batch xs f).out.length = xs.length :=
  List.length_map _

theorem batch_mem (f : X → Meter Y) :
    y ∈ (batch xs f).out ↔ ∃ x ∈ xs, (f x).out = y := List.mem_map

theorem batch_cost {f : X → Meter Y} (le : ∀ x ∈ xs, (f x).work ≤ p) :
    (batch xs f).work ≤ 1+(2+p)*xs.length :=
  Nat.add_le_add_left (total_bound _ (fun x m => Nat.add_le_add_left (le x m) 2)) _

def gatherAll (xs : List X) (f : X → Meter (List Y)) : Meter (List Y) :=
  ⟨xs.flatMap (fun x => (f x).out),1+total (fun x => 3+(f x).work+(f x).out.length) xs⟩

theorem gatherAll_mem (f : X → Meter (List Y)) :
    y ∈ (gatherAll xs f).out ↔ ∃ x ∈ xs, y ∈ (f x).out := List.mem_flatMap

theorem gatherAll_len (f : X → Meter (List Y)) :
    (gatherAll xs f).out.length = total (fun x => (f x).out.length) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change ((f x).out ++ (gatherAll xs f).out).length = _
    rw [List.length_append,ih,total]

theorem gatherAll_cost {f : X → Meter (List Y)}
    (a : ∀ x ∈ xs, (f x).work ≤ p) (b : ∀ x ∈ xs, (f x).out.length ≤ q) :
    (gatherAll xs f).work ≤ 1+(3+p+q)*xs.length ∧
    (gatherAll xs f).out.length ≤ q*xs.length :=
  ⟨Nat.add_le_add_left (total_bound _ (fun x m =>
    Nat.add_le_add (Nat.add_le_add_left (a x m) 3) (b x m))) _,
   by rw [gatherAll_len]; exact total_bound _ b⟩

end Diameter.Meter
