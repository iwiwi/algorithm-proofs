module

public import Shellsort.Tests.V55

@[expose] public section
namespace Shellsort.Data
open Grid

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

theorem verified348 : PageOk book 348 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified349 : PageOk book 349 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified350 : PageOk book 350 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified351 : PageOk book 351 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified352 : PageOk book 352 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified353 : PageOk book 353 := by
  exact page_ok _ _ (by decide +kernel)

theorem segment58 : Checked book 348 354 :=
  (Checked.join (Checked.join (Checked.join (Checked.one verified348) (Checked.one verified349)) (Checked.join (Checked.one verified350) (Checked.one verified351))) (Checked.join (Checked.one verified352) (Checked.one verified353)))

end Shellsort.Data
