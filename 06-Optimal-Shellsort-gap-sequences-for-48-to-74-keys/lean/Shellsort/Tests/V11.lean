module

public import Shellsort.Tests.V08

@[expose] public section
namespace Shellsort.Data
open Grid

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

theorem verified066 : PageOk book 66 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified067 : PageOk book 67 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified068 : PageOk book 68 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified069 : PageOk book 69 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified070 : PageOk book 70 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified071 : PageOk book 71 := by
  exact page_ok _ _ (by decide +kernel)

theorem segment11 : Checked book 66 72 :=
  (Checked.join (Checked.join (Checked.join (Checked.one verified066) (Checked.one verified067)) (Checked.join (Checked.one verified068) (Checked.one verified069))) (Checked.join (Checked.one verified070) (Checked.one verified071)))

end Shellsort.Data
