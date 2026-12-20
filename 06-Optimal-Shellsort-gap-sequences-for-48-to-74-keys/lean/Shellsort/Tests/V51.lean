module

public import Shellsort.Tests.V48

@[expose] public section
namespace Shellsort.Data
open Grid

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

theorem verified306 : PageOk book 306 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified307 : PageOk book 307 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified308 : PageOk book 308 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified309 : PageOk book 309 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified310 : PageOk book 310 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified311 : PageOk book 311 := by
  exact page_ok _ _ (by decide +kernel)

theorem segment51 : Checked book 306 312 :=
  (Checked.join (Checked.join (Checked.join (Checked.one verified306) (Checked.one verified307)) (Checked.join (Checked.one verified308) (Checked.one verified309))) (Checked.join (Checked.one verified310) (Checked.one verified311)))

end Shellsort.Data
