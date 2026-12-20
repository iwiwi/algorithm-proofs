module

public import Interval.StepDye

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

theorem mask_ok (h : Heap τ) (k : Point τ) (p q : Two τ) :
    let z := Phys.masking h k p q
    Fires (.mask h k p q) (meter z) (16*z.code.time) (16*z.code.high) := by
  simp only [Phys.masking]
  enter_step
  rw [dispatch,op_mask]
  refine invoke (first_ok ..) ?_ (by arith_step) (by arith_step)
  rw [resume,k_sampleMask]
  refine invoke (first_ok ..) ?_ (by arith_step) (by arith_step)
  simp only [resume,k_selected]
  cases e : (if sameTag (Phys.edge h p.full) (Phys.firstTag h h.length q.full).value then
      Rope.pick (Phys.edge h p.mask) (Phys.firstTag h h.length q.mask).value else none) with
  | none =>
    dsimp only
    refine invoke (merge_ok ..) ?_ (by arith_step) (by arith_step)
    rw [resume,k_increase]
    stop_step
  | some x =>
    dsimp only
    refine invoke (spread_ok ..) ?_ (by arith_step) (by arith_step)
    rw [resume,k_increase]
    stop_step

theorem fuse_ok (h : Heap τ) (k : Point τ) (p q : Two τ) :
    let z := Phys.fusing h k p q
    Fires (.fuse h k p q) (meter z) (16*z.code.time) (16*z.code.high) := by
  simp only [Phys.fusing]
  enter_step
  rw [dispatch,op_fuse]
  refine invoke (merge_ok ..) ?_ (by arith_step) (by arith_step)
  simp only [resume,k_fuseFull,meter]
  refine invoke (mask_ok ..) ?_ (by arith_step) (by arith_step)
  rw [resume,k_fuseMask]
  stop_step

end Engine
end Interval.Live
