module

public import RangeMode.AgPatchPrepare

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Probe Thin

variable {I : Type} {e : Env I} {t u n s : I → Nat} {v : I → Mem} {b : I → Bool}

theorem Writes.empty (hz : ∀ i, n i=0) : Writes e n v t s := by
  have hc : Access e (fun _ => 0) (fun _ _ => 0) (fun _ => 0) :=
    ⟨fun _ _ _ => Know.zero _⟩
  refine (((Writes.constant (Know.zero _) hc).mono (fun _ => Nat.zero_le _)).resize
    (fun i => (hz i).symm)).congr ?_
  intro i j hj; have := hz i; omega

theorem Writes.gated (hb : Test e b u) (hw : Writes e n v t s) :
    Writes e (fun i => bit (b i)*n i) v (fun i => u i+bit (b i)*t i) s := by
  apply Writes.pin (hb.bit.mono (fun _ => Nat.le_add_right ..))
  intro J g f hf hk
  apply Writes.casesLE hk (Know.zero g)
  · apply Writes.empty
    intro i
    have h : bit (b (f i.val))≤0 := i.property
    simp [Nat.eq_zero_of_le_zero h]
  have hh := g.on_refines (Subtype.val (p:=fun j => 0<bit (b (f j))))
  refine ((hw.pull (hf.trans hh)).resize ?_).mono ?_
  · intro i
    have h : 0<bit (b (f i.val)) := i.property
    have hp : bit (b (f i.val))=1 := by cases he : b (f i.val) <;> simp [he,bit] at h ⊢
    simp only [hp,Nat.one_mul]
  intro i
  exact Nat.le_trans (Nat.le_mul_of_pos_left _ (show 0<bit (b (f i.val)) from i.property))
    (Nat.le_add_left ..)

end RangeMode.AG
