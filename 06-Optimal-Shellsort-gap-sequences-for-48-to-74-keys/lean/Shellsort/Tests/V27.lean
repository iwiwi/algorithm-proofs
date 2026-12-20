module

public import Shellsort.Tests.V24

@[expose] public section
namespace Shellsort.Data
open Grid

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

theorem verified162 : PageOk book 162 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified163 : PageOk book 163 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified164 : PageOk book 164 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified165 : PageOk book 165 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified166 : PageOk book 166 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified167 : PageOk book 167 := by
  exact page_ok _ _ (by decide +kernel)

theorem segment27 : Checked book 162 168 :=
  (Checked.join (Checked.join (Checked.join (Checked.one verified162) (Checked.one verified163)) (Checked.join (Checked.one verified164) (Checked.one verified165))) (Checked.join (Checked.one verified166) (Checked.one verified167)))

end Shellsort.Data
