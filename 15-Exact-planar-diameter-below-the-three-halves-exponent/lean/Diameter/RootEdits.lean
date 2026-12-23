module

public import Diameter.RowPass

@[expose] public section

/-!
# Explicit rows at boundary roots and amortized edge updates
-/

namespace Diameter.RowPlan

open Planar.QCircuit Planar.Credit Probe Rope

variable {V D : Type} {b n h k : Nat}

def takeCost (via : V → Option D) (fee : D → Nat) (x : V) :=
  match via x with
  | none => 0
  | some d => fee d

theorem charged (I : Index V n) (J : Index D h) {via : V → Option D}
    (one : ∀ x y d, via x = some d → via y = some d → x = y) (fee : D → Nat) :
    total (takeCost via fee) I.list ≤ total fee J.list := by
  classical
  let pay (x : V) (d : D) := @ite Nat (via x = some d) (Classical.propDecidable _) (fee d) 0
  apply Nat.le_trans (m:=total (fun x => total (pay x) J.list) I.list)
  · apply total_le;intro x _
    unfold takeCost
    split
    · omega
    next d e =>
      have t := dominates (pay x) (J.all d)
      simpa [pay,e] using t
  rw [total_swap]
  apply total_le
  intro d _
  exact total_pick I.list I.unique (fun _ => fee d)
    (P:=fun x => via x = some d) (fun x y => one x y d) (fun _ _ => Nat.le_refl _)

def cell (f : Fin b → Meter Int) (i : Fin b) : Meter Edit :=
  let v := f i
  ⟨⟨i.val,i.val+1,v.out⟩,v.work+2⟩

def initialEdits (f : Fin b → Meter Int) : Meter (List Edit) :=
  (Meter.batch (Index.fin b).list (cell f)).add (b+1)

theorem init_length (f : Fin b → Meter Int) : (initialEdits f).out.length = b := by
  rw [initialEdits,Meter.add_out,Meter.batch_length,Index.length]

theorem init_work (f : Fin b → Meter Int) (lim : ∀ i, (f i).work ≤ k) :
    (initialEdits f).work ≤ b+1+(1+(2+(k+2))*b) := by
  have h := Meter.batch_cost (xs:=(Index.fin b).list) (f:=cell f) (p:=k+2)
    (fun i _ => Nat.add_le_add_right (lim i) _)
  rw [Index.length] at h
  exact Nat.add_le_add_left h _

theorem init_fits {M : Nat} (f : Fin b → Meter Int) (lim : ∀ i, (f i).out.natAbs ≤ M) :
    Fits b M (initialEdits f).out := by
  intro e h
  obtain ⟨i,_,rfl⟩ := (Meter.batch_mem (xs:=(Index.fin b).list) (cell f)).mp h
  exact ⟨i.isLt,lim _⟩

theorem init_at (f : Fin b → Meter Int) (j : Fin b) :
    amount (initialEdits f).out j.val = (f j).out := by
  have eq (i : Fin b) : (cell f i).out.inc j.val = if i = j then (f j).out else 0 := by
    by_cases e : i = j
    · subst i; simp [cell,Edit.inc]
    exact (ite_eq_right (show ¬(i.val ≤ j.val ∧ j.val < i.val+1) by omega)).trans
      (ite_eq_right e).symm
  suffices ∀ xs : List (Fin b), xs.Nodup →
      amount (xs.map (fun i => (cell f i).out)) j.val = if j ∈ xs then (f j).out else 0 from
    (this _ (Index.fin b).unique).trans (ite_eq_left ((Index.fin b).all _))
  intro xs h
  induction xs with
  | nil => simp [amount_nil]
  | cons i xs ih =>
    obtain ⟨miss,nd⟩ := List.nodup_cons.mp h
    rw [List.map_cons,amount_cons,eq,ih nd]
    by_cases e : i = j
    · subst i;simp [miss]
    simp [e,Ne.symm e]

end Diameter.RowPlan
