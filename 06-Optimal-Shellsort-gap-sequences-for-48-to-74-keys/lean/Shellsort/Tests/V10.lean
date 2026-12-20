module

public import Shellsort.Tests.V07

@[expose] public section
namespace Shellsort.Data
open Grid

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

theorem verified060 : PageOk book 60 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified061 : PageOk book 61 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified062 : PageOk book 62 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified063 : PageOk book 63 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified064 : PageOk book 64 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified065 : PageOk book 65 := by
  exact page_ok _ _ (by decide +kernel)

theorem segment10 : Checked book 60 66 :=
  (Checked.join (Checked.join (Checked.join (Checked.one verified060) (Checked.one verified061)) (Checked.join (Checked.one verified062) (Checked.one verified063))) (Checked.join (Checked.one verified064) (Checked.one verified065)))

end Shellsort.Data
