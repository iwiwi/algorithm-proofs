module

public import Shellsort.Tests.V31

@[expose] public section
namespace Shellsort.Data
open Grid

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

theorem verified204 : PageOk book 204 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified205 : PageOk book 205 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified206 : PageOk book 206 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified207 : PageOk book 207 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified208 : PageOk book 208 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified209 : PageOk book 209 := by
  exact page_ok _ _ (by decide +kernel)

theorem segment34 : Checked book 204 210 :=
  (Checked.join (Checked.join (Checked.join (Checked.one verified204) (Checked.one verified205)) (Checked.join (Checked.one verified206) (Checked.one verified207))) (Checked.join (Checked.one verified208) (Checked.one verified209)))

end Shellsort.Data
