module

public import RangeMode.FineBits

@[expose] public section

namespace RangeMode.Fine
open RAM Machine Machine.Cmd Fringe Concrete

def LowFrequency : Prop :=
  ∃ (f H P C D : Nat) (build ask : Program), 0<f ∧
  ∀ A : List Nat,
    let n := A.length
    let L := n.log2+1
    let r := (L/f).log2
    let v := r-(r.log2+1)
    let B := 2^((L-r-(v+2*r))/2)
    let w := 20*L
    0<n → H≤L → (∀ x ∈ A, x<2^w) →
    B^2*L^4 ≤ D*n*(L.log2+1) ∧
    ∃ t pre, Finishes build w (startPre A) t pre ∧
      Within (128*n) build w (startPre A) t ∧
      t*B≤P*n^2 ∧ pre.reg 0=12*n ∧
      ∀ l z, l<z → z≤n →
        ∃ k out, Finishes ask w (startQuery pre n l z) k out ∧
          Within (128*n) ask w (startQuery pre n l z) k ∧
          Exact A l z (out.reg 0) ∧
          (∀ j, (run ask w (startQuery pre n l z) j).mem=retained pre (12*n)) ∧
          k≤C*(B+(z-l)) ∧
          ((∀ x, (slice A l z).count x<2*B) → k^2*L^4≤C*n*(L.log2+1))

open Cross.Wide (factorW cutoffW)

theorem uniform : LowFrequency := by
  let c := Bulk.standard
  refine ⟨factorW c 1,cutoffW c 1,2*prepRate (factorW c 1),askRate+queryC c,
    Band.coeff c 1,(buildCmd c).program,queryCmd.program,
    Nat.mul_pos (Nat.mul_pos (by decide) c.unit_pos) (by decide),?_⟩
  intro A n L r v B w hn hc keys
  let a := (plan c L hc).val
  have h : Linked c n a := link hn hc
  have eb : a.B=B := h.clock.formula
  rw [← eb]
  obtain ⟨t,pre,ft,wt,hp,hs,hq⟩ := program c A hn hc keys
  refine ⟨h.pace,t,pre,ft,wt,hp,hs,?_⟩
  intro l z hl hz
  obtain ⟨k,out,fk,wk,he,_,hk,hh⟩ := hq l z hl hz
  refine ⟨k,out,fk,wk,he,?_,Nat.le_trans hk (Nat.mul_le_mul_right _
    (Nat.le_add_right _ _)),?_⟩
  · intro j
    rw [readonly]
    change retained pre (pre.reg 0)=_
    rw [hs]
  intro hx
  have hu : inner A a.B l z<2*a.B :=
    Nat.lt_of_le_of_lt (query_inside hl a.bp) (hx (topKey A l z))
  exact Nat.le_trans (hh hu)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)))

end RangeMode.Fine
