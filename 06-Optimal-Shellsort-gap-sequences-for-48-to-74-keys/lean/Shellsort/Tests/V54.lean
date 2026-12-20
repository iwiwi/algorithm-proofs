module

public import Shellsort.Tests.V51

@[expose] public section
namespace Shellsort.Data
open Grid

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

theorem verified324 : PageOk book 324 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified325 : PageOk book 325 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified326 : PageOk book 326 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified327 : PageOk book 327 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified328 : PageOk book 328 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified329 : PageOk book 329 := by
  exact page_ok _ _ (by decide +kernel)

theorem segment54 : Checked book 324 330 :=
  (Checked.join (Checked.join (Checked.join (Checked.one verified324) (Checked.one verified325)) (Checked.join (Checked.one verified326) (Checked.one verified327))) (Checked.join (Checked.one verified328) (Checked.one verified329)))

end Shellsort.Data
