module

public import Interval.CompactPage

@[expose] public section

namespace Interval.Compact
open Retention Direct

variable {τ : Domain} {X : Times τ} {b x a : Nat} {p : Pool} {f : Fresh}
  {A : List Nat} {t : Table τ} {r : Rope τ}

def packedBase (X : Times τ) (r : Rope τ) (i : Nat) :=
  packed ((atRank X i r).getD ⟨0,i⟩)

theorem base_at (s : Rope.Full X b (scan p) r) (le : x ≤ b) :
    packedBase X r x = packed (scan p x) := by
  obtain ⟨F,q,h⟩ := s.rep
  rw [packedBase,represented q (Nat.zero_le _) (Nat.lt_succ_of_le le)]
  exact congrArg packed (h _ le)

theorem base_cuts (s : Rope.Full X b (scan p) r) (reg : Regular (scan p) b) :
    (cuts (packedBase X r) b).length ≤ 2*outputs b p := by
  rw [cuts_agree (fun i le => base_at s (x := i) le),cuts,List.length_map]
  let d := fun i => packed (scan p i)
  let xs := (List.range b).filter fun i => decide (d i ≠ d (i+1))
  have facts (i : Nat) (m : i ∈ xs) : i < b ∧ d i ≠ d (i+1) :=
    ⟨List.mem_range.mp (List.mem_filter.mp m).1,of_decide_eq_true (List.mem_filter.mp m).2⟩
  have sep : Separated d xs := by
    refine (List.pairwise_lt_range.filter _).imp_of_mem ?_
    intro i j m _ h
    exact ⟨i+1,by omega,h,Ne.symm (facts i m).2⟩
  apply full_runs (xs := xs) reg (fun i m => Nat.le_of_lt (facts i m).1) sep
  intro i m
  obtain ⟨h,ne⟩ := facts i m
  have dwn : (scan p (i+1)).count ≤ (scan p i).count := (reg.count (Nat.le_succ i) h).1
  by_cases hi : 2 ≤ (scan p i).count
  · simp [packed,Nat.not_lt.mpr hi]
  · exact False.elim (ne (by simp [d,packed,show (scan p i).count < 2 by omega,
      show (scan p (i+1)).count < 2 by omega]))

/-- The collection source has two empty old maps. Its third input
is the truncated, coalesced full base. Each sparse run, including
a gap between two paints, issues one instruction. -/
def charge (X : Times τ) (b : Nat) (r : Rope τ) : Code → Nat
  | [] => 0
  | _ :: z => (Sources.mk [] [] (cuts (packedBase X r) b)).cost (z.map Prod.fst)

def views (p q : Pool) : Pools
  | .prior => []
  | .base => q
  | .current => p

theorem charged (ok : DataOK X b p f A t) (reg : Regular (scan p) b)
    (s : Rope.Full X b (scan (baseOf f p)) r) (lower : Regular (scan (baseOf f p)) b)
    (room : A.length ≤ a) :
    Apply a (fun v => outputs b (views p (baseOf f p) v))
      (charge X b r (exportPage X t b)) := by
  have size := export_size ok reg
  cases eq : exportPage X t b with
  | nil => exact Apply.skip
  | cons i z =>
    rw [eq,List.length_cons] at size
    unfold charge
    apply Apply.patch (Sources.cost_model _ _ _ (Nat.le_refl _))
    · rw [List.length_map]
      change _ ≤ 16 * min a (outputs b p)
      omega
    · have := base_cuts s lower
      simp only [Sources.runs,List.length_nil,views]
      omega

theorem retain_le {n m k : Nat} (v : Bulk n m k) : n ≤ k := by
  induction v with
  | one => exact Nat.le_refl _
  | join _ _ _ _ _ a b => omega

theorem room (X : Times τ) (b : Nat) (r : Rope τ) (c : Code) :
    c.length ≤ charge X b r c := by
  cases c with
  | nil => exact Nat.le_refl _
  | cons i z =>
    have h := retain_le (Sources.cost_model
      (Sources.mk [] [] (cuts (packedBase X r) b)) (z.map Prod.fst) _ (Nat.le_refl _))
    rw [List.length_cons,← List.length_map (f := Prod.fst) (as := z)]
    exact h

end Interval.Compact
