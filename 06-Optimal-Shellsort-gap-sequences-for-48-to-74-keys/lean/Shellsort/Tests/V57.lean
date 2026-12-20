module

public import Shellsort.Tests.V54

@[expose] public section
namespace Shellsort.Data
open Grid

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

theorem verified342 : PageOk book 342 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified343 : PageOk book 343 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified344 : PageOk book 344 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified345 : PageOk book 345 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified346 : PageOk book 346 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified347 : PageOk book 347 := by
  exact page_ok _ _ (by decide +kernel)

theorem segment57 : Checked book 342 348 :=
  (Checked.join (Checked.join (Checked.join (Checked.one verified342) (Checked.one verified343)) (Checked.join (Checked.one verified344) (Checked.one verified345))) (Checked.join (Checked.one verified346) (Checked.one verified347)))

end Shellsort.Data
