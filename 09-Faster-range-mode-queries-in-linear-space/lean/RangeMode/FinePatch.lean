module

public import RangeMode.FineSplice

@[expose] public section

namespace RangeMode.Fine
open RAM Machine Machine.Cmd Fringe Concrete

variable {A : List Nat} {a : Band.Params} {c : Bulk.Core} {l z B : Nat}
  {r m : Tape} {v : State} {b : Best}

theorem safe (h : Linked c A.length a) (hl : l<z) (hz : z≤A.length)
    (keys : ∀ x ∈ A, x<2^width A.length)
    (hr : Report A a.B l z r) (hs : Same r m v) (hv : Valid (width A.length) v)
    (ho : Opt A (left a.B l z) (right a.B l z) b)
    (he : b=(answer a.board A.length (data a.board A) v).val) :
    Valid (width A.length) (splice v b) := by
  obtain ⟨h₁,h₂,h₃,_,_⟩ := region a.bp hl
  have hb := cap_fits h.clock.pos
  have hf := Nat.le_trans ho.fits (freq_bounded ..)
  have hw : b.key < 2^width A.length := by
    rcases Nat.eq_or_lt_of_le h₂ with hx|hx
    · have hm : inner A a.B l z=0 := empty_peak A (Nat.le_of_eq hx.symm)
      have hp := a.bp
      rw [he,answer,ite_eq_right]
      · exact hv.1 _
      rw [hs.1,hs.1,hr.h6,hr.freq,hm]; omega
    have hk := (ho.exact hx (Nat.le_trans h₃ hz)).2.2.1
    exact keys _ (List.mem_of_mem_drop (List.mem_of_mem_take hk))
  exact ⟨small_put (small_put hv.1 _ hw) _ (by unfold cap at hb; omega),hv.2⟩

theorem resume {Q : Nat} (hp : 0<B) (hl : l<z) (hz : z≤A.length) (hm : Book A B Q m)
    (hr : Report A B l z r) (ho : Opt A (left B l z) (right B l z) b)
    (hs : Same r m v) (hv : Valid (width A.length) (splice v b)) :
    ∃ t out, Finishes finish.program (width A.length) (splice v b) t out ∧
      Within (cap A.length) finish.program (width A.length) (splice v b) t ∧
      t≤(20+296*B)*finish.cost+1 ∧ Exact A l z (out.reg 0) ∧ out.mem=m := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := region hp hl
  obtain ⟨x,hx,ex⟩ := finish_spec (r:=patched r b) hm.pos h₁ h₂ h₃ hz hl
    hr.h0 hr.h1 hr.h2 hr.h10 hr.h11 (by simp [Holds,patched,put]) ho
  have hb := cap_fits (show 0<A.length by omega)
  obtain ⟨t,out,ft,wt,ht,st,_⟩ := segment (ex.le (by omega : _≤20+296*B))
    (Nat.le_of_lt hb) rfl (patched_same hs b) hv
  exact ⟨t,out,ft,wt,ht,by rw [show out.reg 0=x 0 from st.1 0]; exact hx,st.2⟩

end RangeMode.Fine
