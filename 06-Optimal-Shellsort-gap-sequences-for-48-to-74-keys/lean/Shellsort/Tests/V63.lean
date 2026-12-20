module

public import Shellsort.Tests.V60

@[expose] public section
namespace Shellsort.Data
open Grid

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

theorem verified378 : PageOk book 378 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified379 : PageOk book 379 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified380 : PageOk book 380 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified381 : PageOk book 381 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified382 : PageOk book 382 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified383 : PageOk book 383 := by
  exact page_ok _ _ (by decide +kernel)

theorem segment63 : Checked book 378 384 :=
  (Checked.join (Checked.join (Checked.join (Checked.one verified378) (Checked.one verified379)) (Checked.join (Checked.one verified380) (Checked.one verified381))) (Checked.join (Checked.one verified382) (Checked.one verified383)))

end Shellsort.Data
