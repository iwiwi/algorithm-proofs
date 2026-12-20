module

public import Shellsort.Tests.V50

@[expose] public section
namespace Shellsort.Data
open Grid

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

theorem verified318 : PageOk book 318 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified319 : PageOk book 319 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified320 : PageOk book 320 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified321 : PageOk book 321 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified322 : PageOk book 322 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified323 : PageOk book 323 := by
  exact page_ok _ _ (by decide +kernel)

theorem segment53 : Checked book 318 324 :=
  (Checked.join (Checked.join (Checked.join (Checked.one verified318) (Checked.one verified319)) (Checked.join (Checked.one verified320) (Checked.one verified321))) (Checked.join (Checked.one verified322) (Checked.one verified323)))

end Shellsort.Data
