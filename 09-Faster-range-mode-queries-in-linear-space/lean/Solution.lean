module

public import RangeMode.AgRangeMode

@[expose] public section

namespace RangeMode
open RAM Machine AG

/-- One common positive scale, two fixed finite programs and absolute constants.
The two scale inequalities force the order of B independently of the input. -/
def StaticMode : Prop :=
  ∃ size : Nat → Nat, (∀ n, 0 < size n) ∧
    ∃ (build ask : Program) (C c R : Nat), 0<C ∧ 0<c ∧ 0<R ∧
      ∀ A : List Nat, 0<A.length → (∀ x∈A, x<2^words 20 A.length) →
        let n := A.length
        let w := words 20 n
        let L := n.log2+1
        let J := L.log2+1
        let B := size n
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
          ∀ policy, Lawful n policy → ∀ k, Dialogue ask A (p.reg 0) budget policy k [] p.mem

theorem static_mode : StaticMode := ⟨AG.parameter, AG.parameter_pos, AG.range_mode⟩

end RangeMode
