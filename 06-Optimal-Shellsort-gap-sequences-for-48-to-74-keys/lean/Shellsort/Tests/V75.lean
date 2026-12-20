module

public import Shellsort.Tests.V72

@[expose] public section
namespace Shellsort.Data
open Grid

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

theorem verified450 : PageOk book 450 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified451 : PageOk book 451 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified452 : PageOk book 452 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified453 : PageOk book 453 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified454 : PageOk book 454 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified455 : PageOk book 455 := by
  exact page_ok _ _ (by decide +kernel)

theorem segment75 : Checked book 450 456 :=
  (Checked.join (Checked.join (Checked.join (Checked.one verified450) (Checked.one verified451)) (Checked.join (Checked.one verified452) (Checked.one verified453))) (Checked.join (Checked.one verified454) (Checked.one verified455)))

end Shellsort.Data
