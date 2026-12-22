module

public import RangeMode.AgOrdinary
public import RangeMode.AgLowerScale

@[expose] public section

namespace RangeMode.AG
open RAM Machine

/-- Both parts of the index are produced by a fixed word program on
the large-input branch. The exponent zero selects ordinary cost. -/
theorem ordinary_assembler : Assembler 0 := by
  obtain ⟨c,hc⟩ := (course_rate.add engine_cheap).sum
  exact assemble_layers (τ:=fun a j => courseTime a j+engineWork a)
    (build_layers (t:=courseTime) (v:=fun a _ => engineWork a) course_build vote_build) c hc

/-- Direct preparation with a charged final clearing pass. -/
theorem ordinary_online : DataStructure (fun n => n^2/parameter n) :=
  ordinary_assembler.direct.full ordinary_floor

/-- Full linear-space result with ordinary preparation. Registers are
initialized at entry. Memory passes verbatim from the constructor to
the first call and between successive calls. Query bounds apply to
each individual invocation, even if chosen from previous outputs. -/
theorem range_mode :
    ∃ (build ask : Program) (C c R : Nat), 0<C ∧ 0<c ∧ 0<R ∧
      ∀ A : List Nat, 0<A.length → (∀ x∈A, x<2^words 20 A.length) →
        let n := A.length
        let w := words 20 n
        let L := n.log2+1
        let J := L.log2+1
        let B := parameter n
        let budget := c*B
        ∃ t p, Finishes build w (startPre A) t p ∧ Valid w p ∧
          Within (C*n) build w (startPre A) t ∧ t*B≤C*n^2 ∧
          p.reg 0+1≤16385*n ∧ (∀ i, p.reg 0≤i → p.mem i=0) ∧
          n*J≤R*B^2*L^4 ∧ budget^2*L^4≤R*n*J ∧
          (∀ l z, l<z → z≤n →
            let s := init [n,l,z,p.reg 0] p.mem
            ∃ j out, Valid w s ∧ Finishes ask w s j out ∧ j≤budget ∧
              Within (p.reg 0+budget) ask w s j ∧
              (∀ k≤j, ∀ i<p.reg 0, (run ask w s k).mem i=p.mem i) ∧
              out.mem=p.mem ∧ Exact A l z (out.reg 0)) ∧
          ∀ policy, Lawful n policy → ∀ k, Dialogue ask A (p.reg 0) budget policy k [] p.mem := by
  obtain ⟨b,q,C,c,r,hC,hc,hr,h⟩ := ordinary_online
  obtain ⟨D,_,hD⟩ := scale_bounds
  refine ⟨b,q,C,c,D+r,hC,hc,by omega,?_⟩
  intro A hn hx
  obtain ⟨t,p,hf,hv,hw,ht,hh,hm,hb,_,hp⟩ := h A hn hx
  have hg := Nat.mul_le_mul_right (parameter A.length) ht
  rw [Nat.mul_assoc] at hg
  refine ⟨t,p,hf,hv,hw,Nat.le_trans hg (Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..)),
    hh,?_,Nat.le_trans (hD _ hn).1
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_add_right ..))),
    Nat.le_trans hb (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_add_left ..))),?_,hp⟩
  · intro i hi
    exact (congrFun hm i).trans (ite_eq_right (Nat.not_lt.mpr hi))
  intro l z hl hz
  obtain ⟨j,out,hs,hf,hj,hw,he,hm,hq,_⟩ := hp (fun _ => (l,z)) (fun _ => ⟨hl,hz⟩) 1
  exact ⟨j,out,hs,hf,hj,hw,he,hm,hq⟩

end RangeMode.AG
