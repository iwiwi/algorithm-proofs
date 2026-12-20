module

public import Shellsort.Tests.V25

@[expose] public section
namespace Shellsort.Data
open Grid

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

theorem verified168 : PageOk book 168 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified169 : PageOk book 169 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified170 : PageOk book 170 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified171 : PageOk book 171 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified172 : PageOk book 172 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified173 : PageOk book 173 := by
  exact page_ok _ _ (by decide +kernel)

theorem segment28 : Checked book 168 174 :=
  (Checked.join (Checked.join (Checked.join (Checked.one verified168) (Checked.one verified169)) (Checked.join (Checked.one verified170) (Checked.one verified171))) (Checked.join (Checked.one verified172) (Checked.one verified173)))

end Shellsort.Data
