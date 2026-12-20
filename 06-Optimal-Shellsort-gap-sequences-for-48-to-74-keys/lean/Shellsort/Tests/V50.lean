module

public import Shellsort.Tests.V47

@[expose] public section
namespace Shellsort.Data
open Grid

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

theorem verified300 : PageOk book 300 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified301 : PageOk book 301 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified302 : PageOk book 302 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified303 : PageOk book 303 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified304 : PageOk book 304 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified305 : PageOk book 305 := by
  exact page_ok _ _ (by decide +kernel)

theorem segment50 : Checked book 300 306 :=
  (Checked.join (Checked.join (Checked.join (Checked.one verified300) (Checked.one verified301)) (Checked.join (Checked.one verified302) (Checked.one verified303))) (Checked.join (Checked.one verified304) (Checked.one verified305)))

end Shellsort.Data
