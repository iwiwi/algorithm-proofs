module

public import Shellsort.Tests.V06

@[expose] public section
namespace Shellsort.Data
open Grid

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

theorem verified054 : PageOk book 54 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified055 : PageOk book 55 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified056 : PageOk book 56 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified057 : PageOk book 57 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified058 : PageOk book 58 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified059 : PageOk book 59 := by
  exact page_ok _ _ (by decide +kernel)

theorem segment09 : Checked book 54 60 :=
  (Checked.join (Checked.join (Checked.join (Checked.one verified054) (Checked.one verified055)) (Checked.join (Checked.one verified056) (Checked.one verified057))) (Checked.join (Checked.one verified058) (Checked.one verified059)))

end Shellsort.Data
