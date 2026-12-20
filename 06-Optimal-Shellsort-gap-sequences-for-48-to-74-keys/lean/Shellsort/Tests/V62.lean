module

public import Shellsort.Tests.V59

@[expose] public section
namespace Shellsort.Data
open Grid

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

theorem verified372 : PageOk book 372 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified373 : PageOk book 373 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified374 : PageOk book 374 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified375 : PageOk book 375 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified376 : PageOk book 376 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified377 : PageOk book 377 := by
  exact page_ok _ _ (by decide +kernel)

theorem segment62 : Checked book 372 378 :=
  (Checked.join (Checked.join (Checked.join (Checked.one verified372) (Checked.one verified373)) (Checked.join (Checked.one verified374) (Checked.one verified375))) (Checked.join (Checked.one verified376) (Checked.one verified377)))

end Shellsort.Data
