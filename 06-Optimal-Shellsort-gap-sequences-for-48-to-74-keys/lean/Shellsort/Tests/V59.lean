module

public import Shellsort.Tests.V56

@[expose] public section
namespace Shellsort.Data
open Grid

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

theorem verified354 : PageOk book 354 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified355 : PageOk book 355 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified356 : PageOk book 356 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified357 : PageOk book 357 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified358 : PageOk book 358 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified359 : PageOk book 359 := by
  exact page_ok _ _ (by decide +kernel)

theorem segment59 : Checked book 354 360 :=
  (Checked.join (Checked.join (Checked.join (Checked.one verified354) (Checked.one verified355)) (Checked.join (Checked.one verified356) (Checked.one verified357))) (Checked.join (Checked.one verified358) (Checked.one verified359)))

end Shellsort.Data
