module

public import Shellsort.Tests.V57

@[expose] public section
namespace Shellsort.Data
open Grid

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

theorem verified360 : PageOk book 360 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified361 : PageOk book 361 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified362 : PageOk book 362 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified363 : PageOk book 363 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified364 : PageOk book 364 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified365 : PageOk book 365 := by
  exact page_ok _ _ (by decide +kernel)

theorem segment60 : Checked book 360 366 :=
  (Checked.join (Checked.join (Checked.join (Checked.one verified360) (Checked.one verified361)) (Checked.join (Checked.one verified362) (Checked.one verified363))) (Checked.join (Checked.one verified364) (Checked.one verified365)))

end Shellsort.Data
