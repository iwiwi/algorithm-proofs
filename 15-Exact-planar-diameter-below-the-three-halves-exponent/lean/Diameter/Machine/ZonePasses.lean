module

public import Diameter.Machine.PricePasses
public import Diameter.Price.ZoneData
public meta import Diameter.Machine.Emit

@[expose] public section

open Diameter Diameter.Machine Planar.QCircuit

set_option maxHeartbeats 2000000

/-! Realize the local searches and enumeration from the stored incidence columns. -/

realize_program Price.points
realize_program Price.rawEdges
realize_program_with Price.bottom by pay_pass
realize_program Price.faceDarts
realize_program_with Price.rim by
  intro X Y G u p
  have h : (Price.faceDarts u p).length ≤ u.p.h := by
    rw [Price.face_size]
    exact u.p.G.darts.bound _
  simp [CycleOrder.path.machineCost,CycleOrder.path_eq,Index.length]
  omega
realize_program Price.holes
realize_program_with Price.rims by
  intro X Y G u
  have := u.p.faces
  simp [Index.length]
  omega
realize_program Price.ports
theorem Diameter.Machine.batchMass {X Y : Type} (xs : List X) (f : X → Meter Y) :
    xs.length ≤ (Meter.batch xs f).work := by
  induction xs <;> simp [Meter.batch,Planar.Credit.total] at * <;> omega

realize_program_with Price.reduced by
  intro X Y G n I w u s
  simp
  exact Nat.max_le.mpr ⟨Nat.le_trans (Nat.le_of_eq u.p.G.darts.length.symm)
    (batchMass _ _),Nat.le_refl _⟩
realize_program_with Price.mapped by pay_pass
realize_program_with Price.column by pay_pass
realize_program_with Price.data by
  intro X Y G n I k w u s
  have := u.p.vertices
  have := u.p.mark_bound
  have h := List.length_filter_le (fun d => u.s.port d) u.p.G.darts.list
  simp [Index.length,Price.ports_length] at h ⊢
  omega
realize_program Price.priced
realize_program Price.bundle
