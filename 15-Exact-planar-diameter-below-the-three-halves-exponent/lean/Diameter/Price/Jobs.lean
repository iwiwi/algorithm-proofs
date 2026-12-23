module

public import Diameter.Price.Cell

@[expose] public section

/-!
# Building the list of reusable queries only once
-/

namespace Diameter.Price

open Planar.QCircuit Planar.Credit Meter

variable {X : Type} {n k : Nat} {I : Index X n} {H : Graph X} {x y : X} {c : Int}

variable {Y : Type} {zs : List Y} {f : Y → Meter (Action X)} {m p : Nat}

/-- Materialize each child closure once. Reuse its environment on every pass. -/
def jobs (zs : List Y) (f : Y → Meter (Action X)) : Meter (Action X) :=
  let r := batch zs f
  ⟨fun s => gatherAll r.out fun a => a s,r.work+2⟩

theorem jobs_spec (zs : List Y) (f : Y → Meter (Action X)) (s : Table) (x : X) (z : Int) :
    Found ((jobs zs f).out s).out x z ↔ ∃ y ∈ zs, Found ((f y).out s).out x z := by
  change Found (together (batch zs f).out id s).out x z ↔ _
  rw [found_together]
  constructor
  · rintro ⟨a,m,h⟩
    obtain ⟨y,j,rfl⟩ := (batch_mem f).mp m
    exact ⟨y,j,h⟩
  rintro ⟨y,m,h⟩
  exact ⟨_,(batch_mem f).mpr ⟨y,m,rfl⟩,h⟩

theorem jobs_correct {R : Y → Graph X} (ok : ∀ y ∈ zs, OffersFor I (R y) (f y).out) :
    OffersFor I (combine zs R) (jobs zs f).out := by
  intro p x z
  rw [jobs_spec,←found_together zs (fun y => (f y).out)]
  exact combined ok p x z

def setupFee (p m : Nat) := 1+(2+p)*m+2
def useFee (p m : Nat) := 1+3*m+2*p

theorem jobs_build (h : zs.length ≤ m) (one : ∀ z ∈ zs, (f z).work ≤ p) :
    (jobs zs f).work ≤ setupFee p m :=
  Nat.add_le_add_right (Nat.le_trans (batch_cost one)
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _)) _

theorem jobs_use (h : zs.length ≤ m) (s : Table)
    (cost : total (fun z => volume ((f z).out s)) zs ≤ p) :
    volume ((jobs zs f).out s) ≤ useFee p m := by
  let a := (batch zs f).out
  have len : a.length ≤ m := by unfold a;rw [batch_length];exact h
  let b (r : Action X) := r s
  have z : total (fun r => volume (b r)) a ≤ p := by
    unfold a batch
    dsimp only
    rw [total_map]
    exact cost
  unfold volume at z
  rw [total_add] at z
  change (1+total (fun r => 3+(b r).work+(b r).out.length) a)+
    (gatherAll a b).out.length ≤ _
  rw [gatherAll_len,total_add,total_add,total_const]
  unfold useFee
  omega

theorem jobs_run (h : zs.length ≤ m) (s : Table)
    (one : ∀ z ∈ zs, volume ((f z).out s) ≤ p) :
    volume ((jobs zs f).out s) ≤ useFee (p*m) m :=
  jobs_use h s (Nat.le_trans (total_bound _ one) (Nat.mul_le_mul_left _ h))

end Diameter.Price
