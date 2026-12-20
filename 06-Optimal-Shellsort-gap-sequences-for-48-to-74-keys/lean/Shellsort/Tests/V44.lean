module

public import Shellsort.Tests.V41

@[expose] public section
namespace Shellsort.Data
open Grid

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

theorem verified264 : PageOk book 264 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified265 : PageOk book 265 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified266 : PageOk book 266 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified267 : PageOk book 267 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified268 : PageOk book 268 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified269 : PageOk book 269 := by
  exact page_ok _ _ (by decide +kernel)

theorem segment44 : Checked book 264 270 :=
  (Checked.join (Checked.join (Checked.join (Checked.one verified264) (Checked.one verified265)) (Checked.join (Checked.one verified266) (Checked.one verified267))) (Checked.join (Checked.one verified268) (Checked.one verified269)))

end Shellsort.Data
