module

public import Shellsort.Tests.V76

@[expose] public section
namespace Shellsort.Data
open Grid

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

theorem verified474 : PageOk book 474 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified475 : PageOk book 475 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified476 : PageOk book 476 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified477 : PageOk book 477 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified478 : PageOk book 478 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified479 : PageOk book 479 := by
  exact page_ok _ _ (by decide +kernel)

theorem segment79 : Checked book 474 480 :=
  (Checked.join (Checked.join (Checked.join (Checked.one verified474) (Checked.one verified475)) (Checked.join (Checked.one verified476) (Checked.one verified477))) (Checked.join (Checked.one verified478) (Checked.one verified479)))

end Shellsort.Data
