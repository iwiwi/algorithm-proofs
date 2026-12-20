module

public import Shellsort.Tests.V67

@[expose] public section
namespace Shellsort.Data
open Grid

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

theorem verified420 : PageOk book 420 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified421 : PageOk book 421 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified422 : PageOk book 422 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified423 : PageOk book 423 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified424 : PageOk book 424 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified425 : PageOk book 425 := by
  exact page_ok _ _ (by decide +kernel)

theorem segment70 : Checked book 420 426 :=
  (Checked.join (Checked.join (Checked.join (Checked.one verified420) (Checked.one verified421)) (Checked.join (Checked.one verified422) (Checked.one verified423))) (Checked.join (Checked.one verified424) (Checked.one verified425)))

end Shellsort.Data
