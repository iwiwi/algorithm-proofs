module

public import Shellsort.Tests.V74

@[expose] public section
namespace Shellsort.Data
open Grid

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

theorem verified462 : PageOk book 462 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified463 : PageOk book 463 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified464 : PageOk book 464 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified465 : PageOk book 465 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified466 : PageOk book 466 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified467 : PageOk book 467 := by
  exact page_ok _ _ (by decide +kernel)

theorem segment77 : Checked book 462 468 :=
  (Checked.join (Checked.join (Checked.join (Checked.one verified462) (Checked.one verified463)) (Checked.join (Checked.one verified464) (Checked.one verified465))) (Checked.join (Checked.one verified466) (Checked.one verified467)))

end Shellsort.Data
