module

public import Convolution.Flow.Right

@[expose] public section
set_option autoImplicit false

/-! Match order, charge for visiting the lists, and a key cover
that survives arbitrary signed cancellation. -/

namespace MSSC.Probe

def issue (j : Probe) (D : Mask) (a u : Pair) :=
  (j.pickups D a u).map fun b => j.debit D ((a,u),b)

def block (j : Probe) (D : Mask) (a : Pair) :=
  (chosen j.d j.k j.l).flatMap (j.issue D a)

def blockCost (j : Probe) (D : Mask) (a : Pair) :=
  (chosen j.d j.k j.l).length +
  mass (chosen j.d j.k j.l) (fun u => (j.pickups D a u).length)

theorem split_debits (j : Probe) (D : Mask) :
    (shortlist D j.i j.j).flatMap (j.block D) = j.debits D := by
  unfold block issue
  simp only [pickups,debits,reports,joined,sides,cross,
    List.map_flatMap,List.flatMap_assoc,List.flatMap_map,List.map_map,Function.comp_def]
  rw [List.flatMap_def,List.flatMap_def]
  congr 1
  apply List.map_congr_left
  intro a _
  rw [List.flatMap_def,List.flatMap_def]
  congr 1
  apply List.map_congr_left
  intro u hu
  rw [thin_eq _ _ _ u hu]
  rfl

theorem blocks_le (j : Probe) (D : Mask) :
    mass (shortlist D j.i j.j) (j.blockCost D) ≤ j.debitBill D := by
  have h := j.length_debits D
  rw [← split_debits] at h
  simp only [block,issue,length_bind,List.length_map] at h
  rw [debitBill,setup,size_eq]
  unfold blockCost
  rw [mass_add,mass_const]
  exact Nat.add_le_add (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_left _ _)) h

variable {j : Probe} {D : Mask} {c : Code}

theorem linked_key {p u : Pair} (hd : D.length = j.m) (hp : p ∈ rows D.length)
    (hu : u ∈ chosen j.d j.k j.l) (hh : keepLeft j.i j.j (imageL D p) && broad j.j p) :
    (j.debit D (linked D p u)).1 ∈ j.required := by
  change (flip D p,cup u.1 u.2) ∈ _
  have hl := (mem_parts.mp (chosen_parts hu)).1
  refine List.mem_filter.mpr ⟨mem_cells.mpr ⟨flip_mem hd (hd ▸ hp),mem_layer.mp hl⟩,?_⟩
  simp only [keepLeft,Bool.and_eq_true,decide_eq_true_eq] at hh
  simp only [eligible,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨hh.1.1,hh.2⟩

theorem debits_key (hd : D.length = j.m) {z : Cell × Int} (hz : z ∈ j.debits D) :
    z.1 ∈ j.required := by
  let f (a : Link) : Int := if (j.debit D a).1 ∈ j.required then 0 else 1
  have nn : ∀ a ∈ j.reports D, 0 ≤ f a := by intros; unfold f; split <;> decide
  have he : total (j.reports D) f = 0 := by
    rw [report_sum]
    apply total_vanish
    intro u hu
    apply total_vanish
    intro p hp
    split
    · rename_i h
      simp [f,linked_key hd hp hu h]
    · rfl
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
  have hg := (nonneg_total_zero nn).mp he a ha
  apply Classical.byContradiction
  intro hn
  simp [f,hn] at hg

theorem ledger_key (hc : c.length = j.m) {z : Cell × Int} (hz : z ∈ j.ledger c) :
    z.1 ∈ j.required := by
  obtain ⟨v,_,h⟩ := List.mem_flatMap.mp hz
  exact debits_key ((shift_length c v).trans hc) h

end MSSC.Probe
