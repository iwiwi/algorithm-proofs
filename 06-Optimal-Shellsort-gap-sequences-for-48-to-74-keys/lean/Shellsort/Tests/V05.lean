module

public import Shellsort.Tests.V02

@[expose] public section
namespace Shellsort.Data
open Grid

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

theorem verified030 : PageOk book 30 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified031 : PageOk book 31 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified032 : PageOk book 32 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified033 : PageOk book 33 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified034 : PageOk book 34 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified035 : PageOk book 35 := by
  exact page_ok _ _ (by decide +kernel)

theorem segment05 : Checked book 30 36 :=
  (Checked.join (Checked.join (Checked.join (Checked.one verified030) (Checked.one verified031)) (Checked.join (Checked.one verified032) (Checked.one verified033))) (Checked.join (Checked.one verified034) (Checked.one verified035)))

end Shellsort.Data
