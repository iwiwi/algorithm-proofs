module

public import Shellsort.Tests.V69

@[expose] public section
namespace Shellsort.Data
open Grid

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

theorem verified432 : PageOk book 432 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified433 : PageOk book 433 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified434 : PageOk book 434 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified435 : PageOk book 435 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified436 : PageOk book 436 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified437 : PageOk book 437 := by
  exact page_ok _ _ (by decide +kernel)

theorem segment72 : Checked book 432 438 :=
  (Checked.join (Checked.join (Checked.join (Checked.one verified432) (Checked.one verified433)) (Checked.join (Checked.one verified434) (Checked.one verified435))) (Checked.join (Checked.one verified436) (Checked.one verified437)))

end Shellsort.Data
