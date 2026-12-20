module

public import Shellsort.Tests.V43

@[expose] public section
namespace Shellsort.Data
open Grid

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

theorem verified276 : PageOk book 276 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified277 : PageOk book 277 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified278 : PageOk book 278 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified279 : PageOk book 279 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified280 : PageOk book 280 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified281 : PageOk book 281 := by
  exact page_ok _ _ (by decide +kernel)

theorem segment46 : Checked book 276 282 :=
  (Checked.join (Checked.join (Checked.join (Checked.one verified276) (Checked.one verified277)) (Checked.join (Checked.one verified278) (Checked.one verified279))) (Checked.join (Checked.one verified280) (Checked.one verified281)))

end Shellsort.Data
