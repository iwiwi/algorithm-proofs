module

public import Shellsort.Tests.V33

@[expose] public section
namespace Shellsort.Data
open Grid

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

theorem verified216 : PageOk book 216 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified217 : PageOk book 217 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified218 : PageOk book 218 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified219 : PageOk book 219 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified220 : PageOk book 220 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified221 : PageOk book 221 := by
  exact page_ok _ _ (by decide +kernel)

theorem segment36 : Checked book 216 222 :=
  (Checked.join (Checked.join (Checked.join (Checked.one verified216) (Checked.one verified217)) (Checked.join (Checked.one verified218) (Checked.one verified219))) (Checked.join (Checked.one verified220) (Checked.one verified221)))

end Shellsort.Data
