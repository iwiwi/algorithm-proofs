module

public import Shellsort.Tests.V20

@[expose] public section
namespace Shellsort.Data
open Grid

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

theorem verified138 : PageOk book 138 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified139 : PageOk book 139 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified140 : PageOk book 140 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified141 : PageOk book 141 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified142 : PageOk book 142 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified143 : PageOk book 143 := by
  exact page_ok _ _ (by decide +kernel)

theorem segment23 : Checked book 138 144 :=
  (Checked.join (Checked.join (Checked.join (Checked.one verified138) (Checked.one verified139)) (Checked.join (Checked.one verified140) (Checked.one verified141))) (Checked.join (Checked.one verified142) (Checked.one verified143)))

end Shellsort.Data
