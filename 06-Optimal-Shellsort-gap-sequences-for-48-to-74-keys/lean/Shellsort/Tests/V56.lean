module

public import Shellsort.Tests.V53

@[expose] public section
namespace Shellsort.Data
open Grid

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

theorem verified336 : PageOk book 336 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified337 : PageOk book 337 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified338 : PageOk book 338 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified339 : PageOk book 339 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified340 : PageOk book 340 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified341 : PageOk book 341 := by
  exact page_ok _ _ (by decide +kernel)

theorem segment56 : Checked book 336 342 :=
  (Checked.join (Checked.join (Checked.join (Checked.one verified336) (Checked.one verified337)) (Checked.join (Checked.one verified338) (Checked.one verified339))) (Checked.join (Checked.one verified340) (Checked.one verified341)))

end Shellsort.Data
