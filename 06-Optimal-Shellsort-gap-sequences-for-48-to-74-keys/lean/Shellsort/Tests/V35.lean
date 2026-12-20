module

public import Shellsort.Tests.V32

@[expose] public section
namespace Shellsort.Data
open Grid

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

theorem verified210 : PageOk book 210 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified211 : PageOk book 211 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified212 : PageOk book 212 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified213 : PageOk book 213 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified214 : PageOk book 214 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified215 : PageOk book 215 := by
  exact page_ok _ _ (by decide +kernel)

theorem segment35 : Checked book 210 216 :=
  (Checked.join (Checked.join (Checked.join (Checked.one verified210) (Checked.one verified211)) (Checked.join (Checked.one verified212) (Checked.one verified213))) (Checked.join (Checked.one verified214) (Checked.one verified215)))

end Shellsort.Data
