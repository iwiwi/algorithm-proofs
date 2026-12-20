module

public import Shellsort.Tests.V49

@[expose] public section
namespace Shellsort.Data
open Grid

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

theorem verified312 : PageOk book 312 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified313 : PageOk book 313 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified314 : PageOk book 314 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified315 : PageOk book 315 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified316 : PageOk book 316 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified317 : PageOk book 317 := by
  exact page_ok _ _ (by decide +kernel)

theorem segment52 : Checked book 312 318 :=
  (Checked.join (Checked.join (Checked.join (Checked.one verified312) (Checked.one verified313)) (Checked.join (Checked.one verified314) (Checked.one verified315))) (Checked.join (Checked.one verified316) (Checked.one verified317)))

end Shellsort.Data
