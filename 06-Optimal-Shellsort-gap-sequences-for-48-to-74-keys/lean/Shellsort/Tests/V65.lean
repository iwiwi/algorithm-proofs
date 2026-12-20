module

public import Shellsort.Tests.V62

@[expose] public section
namespace Shellsort.Data
open Grid

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

theorem verified390 : PageOk book 390 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified391 : PageOk book 391 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified392 : PageOk book 392 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified393 : PageOk book 393 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified394 : PageOk book 394 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified395 : PageOk book 395 := by
  exact page_ok _ _ (by decide +kernel)

theorem segment65 : Checked book 390 396 :=
  (Checked.join (Checked.join (Checked.join (Checked.one verified390) (Checked.one verified391)) (Checked.join (Checked.one verified392) (Checked.one verified393))) (Checked.join (Checked.one verified394) (Checked.one verified395)))

end Shellsort.Data
