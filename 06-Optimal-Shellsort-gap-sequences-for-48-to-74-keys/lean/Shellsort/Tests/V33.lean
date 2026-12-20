module

public import Shellsort.Tests.V30

@[expose] public section
namespace Shellsort.Data
open Grid

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

theorem verified198 : PageOk book 198 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified199 : PageOk book 199 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified200 : PageOk book 200 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified201 : PageOk book 201 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified202 : PageOk book 202 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified203 : PageOk book 203 := by
  exact page_ok _ _ (by decide +kernel)

theorem segment33 : Checked book 198 204 :=
  (Checked.join (Checked.join (Checked.join (Checked.one verified198) (Checked.one verified199)) (Checked.join (Checked.one verified200) (Checked.one verified201))) (Checked.join (Checked.one verified202) (Checked.one verified203)))

end Shellsort.Data
