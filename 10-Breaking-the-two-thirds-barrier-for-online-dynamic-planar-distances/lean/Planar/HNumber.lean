module
public import Planar.HAddress

@[expose] public section

namespace Planar.SCPU.Heap
open Cell Credit QCircuit

variable {K n i : Nat} {s : Store} {p : Names} {x : Cell} {z : Int}

theorem Room.number_exact {z : Int} (h : Room K s p (3*(chain z).length)) :
    Builds K s p (3*(chain z).length) (s.number z) (atom z) := by
  rw [chain] at h ⊢
  rw [Store.number]
  by_cases g : z = 0
  · subst z
    rw [dite_eq_left rfl,List.length_singleton,Nat.mul_one] at h
    rw [dite_eq_left rfl,List.length_singleton,Nat.mul_one,dite_eq_left rfl]
    have r := h.make (x:=atom 0) ⟨.inl (by simp [lhs]),.inl rfl⟩ (by intro;contradiction)
    unfold Names.node material at r
    simp [lhs,rhs,tag,h.1.null] at r
    exact r
  simp only [dite_eq_right g,List.length_cons,Nat.mul_add,Nat.mul_one] at h ⊢
  have ih := Room.number_exact (z:=up z) (h.less (by omega))
  obtain ⟨q,d,b⟩ := ih
  have u : Room K (s.number (up z)).1 q 3 := h.after d (by omega)
  have r := u.make (x:=atom z) ⟨by rw [lhs,ite_eq_right g];exact b.1,.inl rfl⟩ (by intro;contradiction)
  simp only [Names.node,material,lhs,rhs,tag,ite_eq_right g,u.1.null,←b.2] at r
  exact d.also r (Nat.le_refl _)
termination_by z.natAbs
decreasing_by exact up_lt g

theorem Room.number (h : Room K s p (3*bits z)) :
    Builds K s p (3*bits z) (s.number z) (atom z) := by
  have l := Nat.mul_le_mul_left 3 (bit_count z)
  exact (h.less l).number_exact.atMost l

theorem chain_sub {z : Int} (b : Valid K s p) (m : atom z ∈ p.L) : chain z ⊆ p.L := by
  rw [chain]
  by_cases g : z = 0
  · subst z;rw [dite_eq_left rfl];intro y e;rw [List.mem_singleton] at e;exact e.symm ▸ m
  rw [dite_eq_right g]
  have t := (b.closed _ m).1
  rw [lhs,ite_eq_right g] at t
  rcases t with t|t
  · contradiction
  exact List.cons_subset.mpr ⟨m,chain_sub b t⟩
termination_by z.natAbs
decreasing_by exact up_lt g

theorem chain_rank {z : Int} (h : x ∈ chain z) : rank x ≤ rank (atom z) := by
  rw [chain] at h
  by_cases g : z = 0
  · subst z;rw [dite_eq_left rfl,List.mem_singleton] at h;rw [h];exact Nat.le_refl _
  rw [dite_eq_right g] at h
  rcases List.mem_cons.mp h with rfl|m
  · exact Nat.le_refl _
  exact Nat.le_trans (chain_rank m) (Nat.le_of_lt (Nat.succ_lt_succ (up_lt g)))
termination_by z.natAbs
decreasing_by exact up_lt g

theorem chain_unique (z : Int) : (chain z).Nodup := by
  rw [chain]
  by_cases g : z = 0
  · simp [g]
  rw [dite_eq_right g,List.nodup_cons]
  refine ⟨fun m => ?_,chain_unique (up z)⟩
  exact Nat.not_le_of_lt (Nat.succ_lt_succ (up_lt g)) (chain_rank m)
termination_by z.natAbs
decreasing_by exact up_lt g

theorem Ptr.scan_atom {z : Int} {n i : Nat} (v : Ptr p i (atom z)) (b : Valid K s p)
    (l : (chain z).length ≤ n) : s.scan n i = (z,(chain z).length) := by
  rw [chain] at l ⊢
  cases n with
  | zero => split at l <;> simp at l
  | succ n =>
    rw [Store.scan,v.slot b]
    by_cases g : z = 0
    · simp [Names.node,material,tag,g]
    simp only [Names.node,material,tag,lhs,dite_eq_right g,ite_eq_right g,digit,List.length_cons] at l ⊢
    have t := (v.1.edges b.closed).1
    rw [lhs,ite_eq_right g] at t
    have ih := Ptr.scan_atom (Ptr.ofMem t) b (Nat.le_of_succ_le_succ l)
    rw [ih,restore]
termination_by n

theorem Ptr.scan (v : Ptr p i x) (b : Valid K s p) :
    s.read K i = x.value ∧ (s.scan K i).2 ≤ bits x.value := by
  unfold Store.read
  cases x with
  | atom z =>
    have m : atom z ∈ p.L := v.1.resolve_left (by intro;contradiction)
    classical
    have d := Cuttings.length_of_subset (chain_unique z) (chain_sub b m)
    rw [v.scan_atom b (Nat.le_trans d (by have := b.capacity;omega))]
    exact ⟨rfl,bit_count _⟩
  | nil | pair =>
    rw [←show p.id _ = i from v.2.symm] <;>
      cases K <;> simp [Store.scan,b.get v.1,Names.node,material,tag,value,bits]

theorem Ptr.read (v : Ptr p i x) (b : Valid K s p) : s.read K i = x.value :=
  (v.scan b).1

end Planar.SCPU.Heap
