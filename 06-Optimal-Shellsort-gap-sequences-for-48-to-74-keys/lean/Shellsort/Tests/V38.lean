module

public import Shellsort.Tests.V35

@[expose] public section
namespace Shellsort.Data
open Grid

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

theorem verified228 : PageOk book 228 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified229 : PageOk book 229 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified230 : PageOk book 230 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified231 : PageOk book 231 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified232 : PageOk book 232 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified233 : PageOk book 233 := by
  exact page_ok _ _ (by decide +kernel)

theorem segment38 : Checked book 228 234 :=
  (Checked.join (Checked.join (Checked.join (Checked.one verified228) (Checked.one verified229)) (Checked.join (Checked.one verified230) (Checked.one verified231))) (Checked.join (Checked.one verified232) (Checked.one verified233)))

end Shellsort.Data
