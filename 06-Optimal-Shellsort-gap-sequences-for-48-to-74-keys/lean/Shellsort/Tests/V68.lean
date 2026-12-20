module

public import Shellsort.Tests.V65

@[expose] public section
namespace Shellsort.Data
open Grid

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

theorem verified408 : PageOk book 408 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified409 : PageOk book 409 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified410 : PageOk book 410 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified411 : PageOk book 411 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified412 : PageOk book 412 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified413 : PageOk book 413 := by
  exact page_ok _ _ (by decide +kernel)

theorem segment68 : Checked book 408 414 :=
  (Checked.join (Checked.join (Checked.join (Checked.one verified408) (Checked.one verified409)) (Checked.join (Checked.one verified410) (Checked.one verified411))) (Checked.join (Checked.one verified412) (Checked.one verified413)))

end Shellsort.Data
