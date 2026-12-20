module

public import Shellsort.Tests.V63

@[expose] public section
namespace Shellsort.Data
open Grid

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

theorem verified396 : PageOk book 396 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified397 : PageOk book 397 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified398 : PageOk book 398 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified399 : PageOk book 399 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified400 : PageOk book 400 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified401 : PageOk book 401 := by
  exact page_ok _ _ (by decide +kernel)

theorem segment66 : Checked book 396 402 :=
  (Checked.join (Checked.join (Checked.join (Checked.one verified396) (Checked.one verified397)) (Checked.join (Checked.one verified398) (Checked.one verified399))) (Checked.join (Checked.one verified400) (Checked.one verified401)))

end Shellsort.Data
