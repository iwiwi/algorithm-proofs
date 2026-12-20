module

public import Shellsort.Tests.V15

@[expose] public section
namespace Shellsort.Data
open Grid

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

theorem verified108 : PageOk book 108 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified109 : PageOk book 109 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified110 : PageOk book 110 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified111 : PageOk book 111 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified112 : PageOk book 112 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified113 : PageOk book 113 := by
  exact page_ok _ _ (by decide +kernel)

theorem segment18 : Checked book 108 114 :=
  (Checked.join (Checked.join (Checked.join (Checked.one verified108) (Checked.one verified109)) (Checked.join (Checked.one verified110) (Checked.one verified111))) (Checked.join (Checked.one verified112) (Checked.one verified113)))

end Shellsort.Data
