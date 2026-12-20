module

public import Shellsort.Tests.V45

@[expose] public section
namespace Shellsort.Data
open Grid

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

theorem verified288 : PageOk book 288 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified289 : PageOk book 289 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified290 : PageOk book 290 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified291 : PageOk book 291 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified292 : PageOk book 292 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified293 : PageOk book 293 := by
  exact page_ok _ _ (by decide +kernel)

theorem segment48 : Checked book 288 294 :=
  (Checked.join (Checked.join (Checked.join (Checked.one verified288) (Checked.one verified289)) (Checked.join (Checked.one verified290) (Checked.one verified291))) (Checked.join (Checked.one verified292) (Checked.one verified293)))

end Shellsort.Data
