module

public import Shellsort.Tests.V46

@[expose] public section
namespace Shellsort.Data
open Grid

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

theorem verified294 : PageOk book 294 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified295 : PageOk book 295 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified296 : PageOk book 296 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified297 : PageOk book 297 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified298 : PageOk book 298 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified299 : PageOk book 299 := by
  exact page_ok _ _ (by decide +kernel)

theorem segment49 : Checked book 294 300 :=
  (Checked.join (Checked.join (Checked.join (Checked.one verified294) (Checked.one verified295)) (Checked.join (Checked.one verified296) (Checked.one verified297))) (Checked.join (Checked.one verified298) (Checked.one verified299)))

end Shellsort.Data
