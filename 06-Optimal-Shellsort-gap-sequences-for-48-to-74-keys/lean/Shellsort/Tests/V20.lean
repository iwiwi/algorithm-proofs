module

public import Shellsort.Tests.V17

@[expose] public section
namespace Shellsort.Data
open Grid

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

theorem verified120 : PageOk book 120 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified121 : PageOk book 121 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified122 : PageOk book 122 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified123 : PageOk book 123 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified124 : PageOk book 124 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified125 : PageOk book 125 := by
  exact page_ok _ _ (by decide +kernel)

theorem segment20 : Checked book 120 126 :=
  (Checked.join (Checked.join (Checked.join (Checked.one verified120) (Checked.one verified121)) (Checked.join (Checked.one verified122) (Checked.one verified123))) (Checked.join (Checked.one verified124) (Checked.one verified125)))

end Shellsort.Data
