module

public import Shellsort.Tests.V58

@[expose] public section
namespace Shellsort.Data
open Grid

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

theorem verified366 : PageOk book 366 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified367 : PageOk book 367 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified368 : PageOk book 368 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified369 : PageOk book 369 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified370 : PageOk book 370 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified371 : PageOk book 371 := by
  exact page_ok _ _ (by decide +kernel)

theorem segment61 : Checked book 366 372 :=
  (Checked.join (Checked.join (Checked.join (Checked.one verified366) (Checked.one verified367)) (Checked.join (Checked.one verified368) (Checked.one verified369))) (Checked.join (Checked.one verified370) (Checked.one verified371)))

end Shellsort.Data
