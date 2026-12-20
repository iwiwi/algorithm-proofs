module

public import Shellsort.Tests.V14

@[expose] public section
namespace Shellsort.Data
open Grid

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

theorem verified102 : PageOk book 102 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified103 : PageOk book 103 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified104 : PageOk book 104 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified105 : PageOk book 105 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified106 : PageOk book 106 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified107 : PageOk book 107 := by
  exact page_ok _ _ (by decide +kernel)

theorem segment17 : Checked book 102 108 :=
  (Checked.join (Checked.join (Checked.join (Checked.one verified102) (Checked.one verified103)) (Checked.join (Checked.one verified104) (Checked.one verified105))) (Checked.join (Checked.one verified106) (Checked.one verified107)))

end Shellsort.Data
