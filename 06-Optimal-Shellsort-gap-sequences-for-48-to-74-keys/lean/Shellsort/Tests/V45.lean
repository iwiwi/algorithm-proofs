module

public import Shellsort.Tests.V42

@[expose] public section
namespace Shellsort.Data
open Grid

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

theorem verified270 : PageOk book 270 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified271 : PageOk book 271 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified272 : PageOk book 272 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified273 : PageOk book 273 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified274 : PageOk book 274 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified275 : PageOk book 275 := by
  exact page_ok _ _ (by decide +kernel)

theorem segment45 : Checked book 270 276 :=
  (Checked.join (Checked.join (Checked.join (Checked.one verified270) (Checked.one verified271)) (Checked.join (Checked.one verified272) (Checked.one verified273))) (Checked.join (Checked.one verified274) (Checked.one verified275)))

end Shellsort.Data
