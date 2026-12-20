module

public import Shellsort.Tests.V26

@[expose] public section
namespace Shellsort.Data
open Grid

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

theorem verified174 : PageOk book 174 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified175 : PageOk book 175 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified176 : PageOk book 176 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified177 : PageOk book 177 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified178 : PageOk book 178 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified179 : PageOk book 179 := by
  exact page_ok _ _ (by decide +kernel)

theorem segment29 : Checked book 174 180 :=
  (Checked.join (Checked.join (Checked.join (Checked.one verified174) (Checked.one verified175)) (Checked.join (Checked.one verified176) (Checked.one verified177))) (Checked.join (Checked.one verified178) (Checked.one verified179)))

end Shellsort.Data
