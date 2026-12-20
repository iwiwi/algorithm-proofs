module

public import Shellsort.Tests.V29

@[expose] public section
namespace Shellsort.Data
open Grid

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

theorem verified192 : PageOk book 192 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified193 : PageOk book 193 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified194 : PageOk book 194 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified195 : PageOk book 195 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified196 : PageOk book 196 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified197 : PageOk book 197 := by
  exact page_ok _ _ (by decide +kernel)

theorem segment32 : Checked book 192 198 :=
  (Checked.join (Checked.join (Checked.join (Checked.one verified192) (Checked.one verified193)) (Checked.join (Checked.one verified194) (Checked.one verified195))) (Checked.join (Checked.one verified196) (Checked.one verified197)))

end Shellsort.Data
