module

public import Convolution.Join.Correction

@[expose] public section
set_option autoImplicit false

namespace MSSC
variable {I A : Type} [Model A] {n : I → Nat} {x : I → A} {p : I → Probe}

theorem Ready.shortResult (h : Ready n x p) :
    ShortTable n (fun i => (p i).result) := by
  let l i := (p i).required
  let u := fun z : AtList l => splits z.2.val.2
  have hl : Small (fun z : AtList l => n z.1) (fun z => (u z).length) := by
    simp only [u,length_splits]
    exact Small.pow2 ((Small.snd h.shortRequired).length.mono fun _ => pop_le _)
  apply ShortTable.on (l := l) (f := fun i => (p i).wanted)
  apply Small.sum (xs := u) (g := fun z v =>
    if (p z.1).score z.2.val.1 z.2.val.1 z.2.val.2 v % ((p z.1).modulus : Int) = 0
    then (p z.1).weight z.2.val.1 v else 0) hl
  obtain ⟨a,ha,hf⟩ := h.F.short.cap
  obtain ⟨b,hb,hg⟩ := h.G.short.cap
  let k := fun z : AtList u => z.1.1
  apply Small.int
  apply ((Small.pow2 (ha.reindex k)).mul (Small.pow2 (hb.reindex k))).le
  intro z
  split
  · rw [Probe.weight,Int.natAbs_mul]
    apply Nat.mul_le_mul _ (hg _ _)
    unfold Probe.coeff; split
    · exact hf _ _
    · exact Nat.zero_le _
  · exact Nat.zero_le _

end MSSC
