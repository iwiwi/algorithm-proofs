module

public import Shellsort.Tests.V12

@[expose] public section
namespace Shellsort.Data
open Grid

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

theorem verified090 : PageOk book 90 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified091 : PageOk book 91 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified092 : PageOk book 92 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified093 : PageOk book 93 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified094 : PageOk book 94 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified095 : PageOk book 95 := by
  exact page_ok _ _ (by decide +kernel)

theorem segment15 : Checked book 90 96 :=
  (Checked.join (Checked.join (Checked.join (Checked.one verified090) (Checked.one verified091)) (Checked.join (Checked.one verified092) (Checked.one verified093))) (Checked.join (Checked.one verified094) (Checked.one verified095)))

end Shellsort.Data
