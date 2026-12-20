module

public import Shellsort.Tests.V18

@[expose] public section
namespace Shellsort.Data
open Grid

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

theorem verified126 : PageOk book 126 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified127 : PageOk book 127 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified128 : PageOk book 128 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified129 : PageOk book 129 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified130 : PageOk book 130 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified131 : PageOk book 131 := by
  exact page_ok _ _ (by decide +kernel)

theorem segment21 : Checked book 126 132 :=
  (Checked.join (Checked.join (Checked.join (Checked.one verified126) (Checked.one verified127)) (Checked.join (Checked.one verified128) (Checked.one verified129))) (Checked.join (Checked.one verified130) (Checked.one verified131)))

end Shellsort.Data
