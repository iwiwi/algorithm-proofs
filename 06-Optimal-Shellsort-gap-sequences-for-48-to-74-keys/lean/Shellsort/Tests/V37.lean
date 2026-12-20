module

public import Shellsort.Tests.V34

@[expose] public section
namespace Shellsort.Data
open Grid

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

theorem verified222 : PageOk book 222 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified223 : PageOk book 223 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified224 : PageOk book 224 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified225 : PageOk book 225 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified226 : PageOk book 226 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified227 : PageOk book 227 := by
  exact page_ok _ _ (by decide +kernel)

theorem segment37 : Checked book 222 228 :=
  (Checked.join (Checked.join (Checked.join (Checked.one verified222) (Checked.one verified223)) (Checked.join (Checked.one verified224) (Checked.one verified225))) (Checked.join (Checked.one verified226) (Checked.one verified227)))

end Shellsort.Data
