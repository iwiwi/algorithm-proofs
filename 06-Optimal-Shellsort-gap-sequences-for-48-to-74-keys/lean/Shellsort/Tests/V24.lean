module

public import Shellsort.Tests.V21

@[expose] public section
namespace Shellsort.Data
open Grid

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

theorem verified144 : PageOk book 144 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified145 : PageOk book 145 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified146 : PageOk book 146 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified147 : PageOk book 147 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified148 : PageOk book 148 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified149 : PageOk book 149 := by
  exact page_ok _ _ (by decide +kernel)

theorem segment24 : Checked book 144 150 :=
  (Checked.join (Checked.join (Checked.join (Checked.one verified144) (Checked.one verified145)) (Checked.join (Checked.one verified146) (Checked.one verified147))) (Checked.join (Checked.one verified148) (Checked.one verified149)))

end Shellsort.Data
