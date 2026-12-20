module

public import Shellsort.Tests.V77

@[expose] public section
namespace Shellsort.Data
open Grid

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

theorem verified480 : PageOk book 480 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified481 : PageOk book 481 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified482 : PageOk book 482 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified483 : PageOk book 483 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified484 : PageOk book 484 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified485 : PageOk book 485 := by
  exact page_ok _ _ (by decide +kernel)

theorem segment80 : Checked book 480 486 :=
  (Checked.join (Checked.join (Checked.join (Checked.one verified480) (Checked.one verified481)) (Checked.join (Checked.one verified482) (Checked.one verified483))) (Checked.join (Checked.one verified484) (Checked.one verified485)))

end Shellsort.Data
