module

public import Shellsort.Tests.V75

@[expose] public section
namespace Shellsort.Data
open Grid

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

theorem verified468 : PageOk book 468 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified469 : PageOk book 469 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified470 : PageOk book 470 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified471 : PageOk book 471 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified472 : PageOk book 472 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified473 : PageOk book 473 := by
  exact page_ok _ _ (by decide +kernel)

theorem segment78 : Checked book 468 474 :=
  (Checked.join (Checked.join (Checked.join (Checked.one verified468) (Checked.one verified469)) (Checked.join (Checked.one verified470) (Checked.one verified471))) (Checked.join (Checked.one verified472) (Checked.one verified473)))

end Shellsort.Data
