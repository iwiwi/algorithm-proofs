module

public import Shellsort.Tests.V10

@[expose] public section
namespace Shellsort.Data
open Grid

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

theorem verified078 : PageOk book 78 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified079 : PageOk book 79 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified080 : PageOk book 80 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified081 : PageOk book 81 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified082 : PageOk book 82 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified083 : PageOk book 83 := by
  exact page_ok _ _ (by decide +kernel)

theorem segment13 : Checked book 78 84 :=
  (Checked.join (Checked.join (Checked.join (Checked.one verified078) (Checked.one verified079)) (Checked.join (Checked.one verified080) (Checked.one verified081))) (Checked.join (Checked.one verified082) (Checked.one verified083)))

end Shellsort.Data
