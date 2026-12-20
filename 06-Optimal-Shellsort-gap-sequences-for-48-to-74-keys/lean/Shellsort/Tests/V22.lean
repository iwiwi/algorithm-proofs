module

public import Shellsort.Tests.V19

@[expose] public section
namespace Shellsort.Data
open Grid

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

theorem verified132 : PageOk book 132 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified133 : PageOk book 133 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified134 : PageOk book 134 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified135 : PageOk book 135 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified136 : PageOk book 136 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified137 : PageOk book 137 := by
  exact page_ok _ _ (by decide +kernel)

theorem segment22 : Checked book 132 138 :=
  (Checked.join (Checked.join (Checked.join (Checked.one verified132) (Checked.one verified133)) (Checked.join (Checked.one verified134) (Checked.one verified135))) (Checked.join (Checked.one verified136) (Checked.one verified137)))

end Shellsort.Data
