module

public import Shellsort.Tests.V36

@[expose] public section
namespace Shellsort.Data
open Grid

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

theorem verified234 : PageOk book 234 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified235 : PageOk book 235 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified236 : PageOk book 236 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified237 : PageOk book 237 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified238 : PageOk book 238 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified239 : PageOk book 239 := by
  exact page_ok _ _ (by decide +kernel)

theorem segment39 : Checked book 234 240 :=
  (Checked.join (Checked.join (Checked.join (Checked.one verified234) (Checked.one verified235)) (Checked.join (Checked.one verified236) (Checked.one verified237))) (Checked.join (Checked.one verified238) (Checked.one verified239)))

end Shellsort.Data
