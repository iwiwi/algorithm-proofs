module
public import Reach.RadixBit

@[expose] public section

/-! Order by stable binary passes. At stage j only equal quotients are constrained. -/
namespace Reach.Radix
open Word Alg Compare
variable {I J X Y : Type} {Γ : Env I} {Δ : Env J} {π : J → I}
  {x y z m n j k B : Nat} {a b c : I → Nat}

abbrev Records (X : Type) := List (Nat × X)

def pass (j : Nat) (L : Records X) :=
  L.filter (fun z => zeroBit j z.1) ++ L.filter (fun z => !zeroBit j z.1)

def stage (L : Records X) : Nat → Records X
  | 0 => L
  | j+1 => pass j (stage L j)

theorem perm (L : Records X) (j : Nat) : (stage L j).Perm L := by
  induction j with
  | zero => exact List.Perm.refl _
  | succ j ih => exact (List.filter_append_perm (fun z : Nat × X => zeroBit j z.1) _).trans ih

theorem ordered (L : Records X) (j : Nat) :
    (stage L j).Pairwise (fun a b => quot a.1 j = quot b.1 j → a.1 ≤ b.1) := by
  induction j with
  | zero => exact List.pairwise_of_forall (fun _ _ e => Nat.le_of_eq e)
  | succ j ih =>
    rw [stage,pass,List.pairwise_append]
    refine ⟨(ih.filter _).imp_of_mem ?_,(ih.filter _).imp_of_mem ?_,?_⟩
    · exact fun ha hb h e => h (same_quot e
        ((List.mem_filter.mp ha).2.trans (List.mem_filter.mp hb).2.symm))
    · intro a b ha hb h e
      apply h (same_quot e _)
      simp at ha hb; rw [ha.2,hb.2]
    · intro a ha b hb e
      simp at ha hb
      exact Nat.le_of_lt (lt_quot e ha.2 hb.2)

def cap (L : Records X) (s : Nat := 0) := L.foldl (fun k z => Nat.max k z.1) s

theorem capped (L : Records X) (s : Nat) :
    s ≤ cap L s ∧ ∀ z ∈ L, z.1 ≤ cap L s := by
  induction L generalizing s with
  | nil => simp [cap]
  | cons z L ih =>
    obtain ⟨h,r⟩ := ih (Nat.max s z.1)
    change s ≤ cap L (Nat.max s z.1) ∧ _
    refine ⟨Nat.le_trans (Nat.le_max_left ..) h,?_⟩
    intro x m
    rcases List.mem_cons.mp m with rfl | t
    · exact Nat.le_trans (Nat.le_max_right ..) h
    · exact r x t

def sort (L : Records X) := stage L (halves (cap L)).length

theorem sort_perm (L : Records X) : (sort L).Perm L := perm L _

theorem sort_mem {e : Nat × X} {L : Records X} : e ∈ sort L ↔ e ∈ L :=
  (sort_perm _).mem_iff

theorem sorted (L : Records X) : (sort L).Pairwise (fun a b => a.1 ≤ b.1) := by
  apply (ordered L (halves (cap L)).length).imp_of_mem
  intro a b ha hb q
  have h (z : Nat × X) (m : z ∈ sort L) :=
    quot_mono ((capped L 0).2 z (sort_mem.mp m)) (halves (cap L)).length
  have s := h a ha
  have t := h b hb
  rw [exhausted] at s t
  exact q (by omega)

end Reach.Radix
