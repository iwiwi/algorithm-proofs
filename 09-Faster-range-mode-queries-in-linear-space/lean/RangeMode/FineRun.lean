module

public import RangeMode.FinePrepare

@[expose] public section

namespace RangeMode.Fine
open RAM Machine Machine.Cmd Fringe Concrete

variable {A : List Nat} {B Q l z : Nat} {pre : State}

theorem query (h : Shape A.length B Q) (hv : Valid (width A.length) pre)
    (hw : pre.reg 0=12*A.length)
    (hm : Book A B Q (retained pre (pre.reg 0))) (hl : l<z) (hz : z≤A.length) :
    ∃ t out, Finishes queryCmd.program (width A.length) (startQuery pre A.length l z) t out ∧
      Within (cap A.length) queryCmd.program (width A.length) (startQuery pre A.length l z) t ∧
      t ≤ askRate*(B+if 2*B≤inner A B l z then z-l else 0) ∧
      Exact A l z (out.reg 0) ∧ out.mem=retained pre (pre.reg 0) := by
  have hb := cap_fits h.pos
  have hx : ∀ x ∈ [A.length,l,z,pre.reg 0], x < 2^width A.length := by
    intro x he; simp at he; unfold cap at hb; omega
  have hs : Small (width A.length) (retained pre (pre.reg 0)) := by
    intro i; unfold retained; split
    · exact hv.2 _
    exact Nat.zero_lt_of_lt hb
  obtain ⟨u,hu,eu⟩ := solve (r:=input [A.length,l,z,pre.reg 0]) h hm hl hz rfl rfl rfl
  obtain ⟨t,b,fb,wb,ht,hr,he,_⟩ := eu.program (Nat.le_of_lt hb) (by simp) hx hs
  refine ⟨t,b,fb,wb,?_,by rwa [hr],he⟩
  let k := B+if 2*B≤inner A B l z then z-l else 0
  have hp : 0<k := Nat.lt_of_lt_of_le h.bp (Nat.le_add_right _ _)
  have hk : allowance A B l z≤348*k := by
    have := h.bp; unfold allowance k; split <;> omega
  have := Nat.mul_le_mul_right queryCmd.cost hk
  change t≤askRate*k
  rw [askRate,Nat.add_mul,Nat.one_mul,Nat.mul_right_comm]
  omega

theorem query_inside (hl : l<z) (hb : 0<B) :
    inner A B l z ≤ peak A l z := by
  obtain ⟨h₁,h₂,h₃,_⟩ := region hb hl
  let x := topKey A (left B l z) (right B l z)
  apply Nat.le_trans _ (upper A l z x)
  rw [freq_add A x h₁ (Nat.le_trans h₂ h₃),freq_add A x h₂ h₃]
  change freq A _ _ x≤_
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem readonly {w : Nat} {s : State} (t : Nat) :
    (run queryCmd.program w s t).mem = s.mem := by
  have hc : queryCmd.program.all (checkInstruction true queryCmd.program.length) = true := by
    decide +kernel
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run]
    dsimp only
    split
    · exact ih
    · rename_i ins h
      have he := List.all_eq_true.mp hc ins (List.mem_of_getElem? h)
      cases ins <;> first | exact ih | simp [checkInstruction] at he

end RangeMode.Fine
