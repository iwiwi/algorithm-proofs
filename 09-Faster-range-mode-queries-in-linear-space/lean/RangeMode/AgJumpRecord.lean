module

public import RangeMode.AgJumpPage

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin Probe Packed Deep Jump

variable {I : Type} {e : Env I} {a : I → Band.Params} {n q x j : I → Nat} {v : I → Tape}

theorem JumpData.ranked (p : JumpData e a (fun i => (a i).t) v) :
    Access e (fun i => (a i).t) (fun i => Rise.rank (v i)) (fun i => (a i).Z^4) := by
  constructor
  intro J g f j hf hj hi
  have hg := p.pull hf
  have ha : Access g j (fun i k => bit (change (v (f i)) k)) (fun i => (a (f i)).L+1) :=
    ⟨fun h hk hl => p.rise.get (hf.trans h) hk (fun i => Nat.lt_trans (hl i) (hi _))⟩
  have hw : Word g (fun i => weight (j i) (change (v (f i)))) := by
    apply hg.nat
    intro i; rw [pop_rank]; exact (hg.row i).row.at_most _
  apply ((ha.sum hg.room hj hw).mono _).congr
  · exact fun i => pop_rank _ _
  exact fun i => step_raise (twoZ _) (Nat.le_trans (Nat.le_of_lt (hi i)) (a (f i)).tiny)
    (depth_cost _)

theorem JumpData.answer (p : JumpData e a (fun i => (a i).t) v)
    (hx : Know e x) (hw : Word e (fun i => x i+1)) :
    Eval e (fun i => v i (Rise.position (v i) (a i).t (x i+1-v i 0)))
      (fun i => (a i).Z^7) := by
  have h₀ := p.values.get (Refines.refl _) (Know.zero _) (fun _ => Nat.succ_pos _)
  apply (h₀.mono (s:=fun i => (a i).Z^7)
    (fun i => Nat.le_trans (depth_cost _) ((a i).power (by decide)))).letVal
  intro g hf h
  have hg := p.pull hf
  have hy := ((hx.add p.room.one hw).pull hf).sub h
  have hn : ∀ i, (a i).t ≤ 2^(a i).L := fun i => Nat.le_trans (a i).tiny (ZN _)
  have hl := lower_bound hg.room hg.L hg.logBits hg.t hn hg.ranked
    (fun _ => Rise.rank_mono _) hy
  apply (hg.values.mono (s:=fun i => (a i).Z^7)
    (fun i => Nat.le_trans (depth_cost _) ((a i).power (by decide)))).index
  · exact hl.mono (fun i => step_by _ (depth_cost _) (Nat.le_refl _))
  exact fun _ => Nat.lt_succ_of_le (threshold_le ..)

theorem JumpData.record (p : JumpData e a n v) (hq : Know e q)
    (he : ∀ i, q i*(a i).t=n i) (hp : ∀ i, 0<q i) (hx : Know e x)
    (hw : Word e (fun i => x i+1)) (hj : Know e j) :
    Signed e (fun i => Jump.record (q i) (a i).t (v i) (x i) (j i))
      (fun i => (a i).Z^7) := by
  let u := fun i => owner (q i) (a i).t (v i) (x i)
  let r := fun i => piece (a i).t (v i) (u i)
  let t := fun i => (a i).Z^7
  let y := fun i => if j i=0 then u i else if j i=1 then maskWord (a i).t (change (r i))
    else r i (Rise.position (r i) (a i).t (x i+1-r i 0))
  suffices hh : Eval e y t by
    apply (Signed.ofNat hh).congr
    intro i; simp only [Jump.record,y,u,r]; split <;> first | rfl | split <;> rfl
  apply ((p.ownerAt hq he hx hw).mono (s:=t) (fun i => (a i).power (by decide))).letVal
  intro g hf hu
  have hg := p.pull hf
  have hs := hg.sectionAt he hu (fun i => owner_lt (hp i) _ _ _)
  have ha := hs.answer (hx.pull hf) (hw.pull hf)
  have hm := hs.mask.mono (s:=t) (fun i => (a i).power (by decide))
  have hk := hj.pull hf
  apply Eval.casesLE hk (Know.zero _)
  · apply ((hu.cut _).eval _).congr
    intro i; unfold y; rw [ite_eq_left (show j i.val=0 from Nat.eq_zero_of_le_zero i.property)]
  apply Eval.casesLE (hk.cut _) (hg.room.one.cut _)
  · apply (hm.cut _ |>.cut _).congr
    intro i; have ha : j i.val.val≤1 := i.property; have hb : 0<j i.val.val := i.val.property
    unfold y; rw [ite_eq_right (by omega),ite_eq_left (by omega)]; rfl
  apply (ha.cut _ |>.cut _).congr
  intro i; have hh : 1<j i.val.val := i.property
  unfold y; rw [ite_eq_right (by omega),ite_eq_right (by omega)]; rfl

end RangeMode.AG
