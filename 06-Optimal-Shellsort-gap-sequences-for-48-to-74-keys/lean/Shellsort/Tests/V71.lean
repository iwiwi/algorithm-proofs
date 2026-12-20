module

public import Shellsort.Tests.V68

@[expose] public section
namespace Shellsort.Data
open Grid

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

theorem verified426 : PageOk book 426 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified427 : PageOk book 427 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified428 : PageOk book 428 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified429 : PageOk book 429 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified430 : PageOk book 430 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified431 : PageOk book 431 := by
  exact page_ok _ _ (by decide +kernel)

theorem segment71 : Checked book 426 432 :=
  (Checked.join (Checked.join (Checked.join (Checked.one verified426) (Checked.one verified427)) (Checked.join (Checked.one verified428) (Checked.one verified429))) (Checked.join (Checked.one verified430) (Checked.one verified431)))

end Shellsort.Data
