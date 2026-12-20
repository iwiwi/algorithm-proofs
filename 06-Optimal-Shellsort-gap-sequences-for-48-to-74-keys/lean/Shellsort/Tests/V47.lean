module

public import Shellsort.Tests.V44

@[expose] public section
namespace Shellsort.Data
open Grid

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

theorem verified282 : PageOk book 282 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified283 : PageOk book 283 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified284 : PageOk book 284 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified285 : PageOk book 285 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified286 : PageOk book 286 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified287 : PageOk book 287 := by
  exact page_ok _ _ (by decide +kernel)

theorem segment47 : Checked book 282 288 :=
  (Checked.join (Checked.join (Checked.join (Checked.one verified282) (Checked.one verified283)) (Checked.join (Checked.one verified284) (Checked.one verified285))) (Checked.join (Checked.one verified286) (Checked.one verified287)))

end Shellsort.Data
