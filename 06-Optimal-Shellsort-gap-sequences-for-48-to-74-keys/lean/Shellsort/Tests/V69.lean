module

public import Shellsort.Tests.V66

@[expose] public section
namespace Shellsort.Data
open Grid

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

theorem verified414 : PageOk book 414 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified415 : PageOk book 415 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified416 : PageOk book 416 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified417 : PageOk book 417 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified418 : PageOk book 418 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified419 : PageOk book 419 := by
  exact page_ok _ _ (by decide +kernel)

theorem segment69 : Checked book 414 420 :=
  (Checked.join (Checked.join (Checked.join (Checked.one verified414) (Checked.one verified415)) (Checked.join (Checked.one verified416) (Checked.one verified417))) (Checked.join (Checked.one verified418) (Checked.one verified419)))

end Shellsort.Data
