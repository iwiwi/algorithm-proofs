module

public import Shellsort.Tests.V03

@[expose] public section
namespace Shellsort.Data
open Grid

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

theorem verified036 : PageOk book 36 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified037 : PageOk book 37 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified038 : PageOk book 38 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified039 : PageOk book 39 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified040 : PageOk book 40 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified041 : PageOk book 41 := by
  exact page_ok _ _ (by decide +kernel)

theorem segment06 : Checked book 36 42 :=
  (Checked.join (Checked.join (Checked.join (Checked.one verified036) (Checked.one verified037)) (Checked.join (Checked.one verified038) (Checked.one verified039))) (Checked.join (Checked.one verified040) (Checked.one verified041)))

end Shellsort.Data
