module

public import Shellsort.Tests.V70

@[expose] public section
namespace Shellsort.Data
open Grid

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

theorem verified438 : PageOk book 438 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified439 : PageOk book 439 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified440 : PageOk book 440 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified441 : PageOk book 441 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified442 : PageOk book 442 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified443 : PageOk book 443 := by
  exact page_ok _ _ (by decide +kernel)

theorem segment73 : Checked book 438 444 :=
  (Checked.join (Checked.join (Checked.join (Checked.one verified438) (Checked.one verified439)) (Checked.join (Checked.one verified440) (Checked.one verified441))) (Checked.join (Checked.one verified442) (Checked.one verified443)))

end Shellsort.Data
