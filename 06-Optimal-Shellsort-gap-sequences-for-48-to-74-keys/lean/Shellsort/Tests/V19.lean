module

public import Shellsort.Tests.V16

@[expose] public section
namespace Shellsort.Data
open Grid

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

theorem verified114 : PageOk book 114 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified115 : PageOk book 115 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified116 : PageOk book 116 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified117 : PageOk book 117 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified118 : PageOk book 118 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified119 : PageOk book 119 := by
  exact page_ok _ _ (by decide +kernel)

theorem segment19 : Checked book 114 120 :=
  (Checked.join (Checked.join (Checked.join (Checked.one verified114) (Checked.one verified115)) (Checked.join (Checked.one verified116) (Checked.one verified117))) (Checked.join (Checked.one verified118) (Checked.one verified119)))

end Shellsort.Data
