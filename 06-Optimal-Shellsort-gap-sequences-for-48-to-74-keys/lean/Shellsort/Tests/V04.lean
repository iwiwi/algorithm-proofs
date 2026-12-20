module

public import Shellsort.Tests.V01

@[expose] public section
namespace Shellsort.Data
open Grid

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

theorem verified024 : PageOk book 24 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified025 : PageOk book 25 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified026 : PageOk book 26 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified027 : PageOk book 27 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified028 : PageOk book 28 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified029 : PageOk book 29 := by
  exact page_ok _ _ (by decide +kernel)

theorem segment04 : Checked book 24 30 :=
  (Checked.join (Checked.join (Checked.join (Checked.one verified024) (Checked.one verified025)) (Checked.join (Checked.one verified026) (Checked.one verified027))) (Checked.join (Checked.one verified028) (Checked.one verified029)))

end Shellsort.Data
