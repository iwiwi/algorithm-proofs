module

public import Shellsort.Tests.V73

@[expose] public section
namespace Shellsort.Data
open Grid

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

theorem verified456 : PageOk book 456 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified457 : PageOk book 457 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified458 : PageOk book 458 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified459 : PageOk book 459 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified460 : PageOk book 460 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified461 : PageOk book 461 := by
  exact page_ok _ _ (by decide +kernel)

theorem segment76 : Checked book 456 462 :=
  (Checked.join (Checked.join (Checked.join (Checked.one verified456) (Checked.one verified457)) (Checked.join (Checked.one verified458) (Checked.one verified459))) (Checked.join (Checked.one verified460) (Checked.one verified461)))

end Shellsort.Data
