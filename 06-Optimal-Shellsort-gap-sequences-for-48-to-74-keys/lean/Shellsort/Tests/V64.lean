module

public import Shellsort.Tests.V61

@[expose] public section
namespace Shellsort.Data
open Grid

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

theorem verified384 : PageOk book 384 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified385 : PageOk book 385 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified386 : PageOk book 386 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified387 : PageOk book 387 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified388 : PageOk book 388 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified389 : PageOk book 389 := by
  exact page_ok _ _ (by decide +kernel)

theorem segment64 : Checked book 384 390 :=
  (Checked.join (Checked.join (Checked.join (Checked.one verified384) (Checked.one verified385)) (Checked.join (Checked.one verified386) (Checked.one verified387))) (Checked.join (Checked.one verified388) (Checked.one verified389)))

end Shellsort.Data
