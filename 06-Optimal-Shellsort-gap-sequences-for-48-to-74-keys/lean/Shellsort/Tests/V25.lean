module

public import Shellsort.Tests.V22

@[expose] public section
namespace Shellsort.Data
open Grid

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

theorem verified150 : PageOk book 150 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified151 : PageOk book 151 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified152 : PageOk book 152 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified153 : PageOk book 153 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified154 : PageOk book 154 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified155 : PageOk book 155 := by
  exact page_ok _ _ (by decide +kernel)

theorem segment25 : Checked book 150 156 :=
  (Checked.join (Checked.join (Checked.join (Checked.one verified150) (Checked.one verified151)) (Checked.join (Checked.one verified152) (Checked.one verified153))) (Checked.join (Checked.one verified154) (Checked.one verified155)))

end Shellsort.Data
