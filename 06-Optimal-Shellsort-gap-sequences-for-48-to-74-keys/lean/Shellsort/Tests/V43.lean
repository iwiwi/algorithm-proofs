module

public import Shellsort.Tests.V40

@[expose] public section
namespace Shellsort.Data
open Grid

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

theorem verified258 : PageOk book 258 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified259 : PageOk book 259 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified260 : PageOk book 260 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified261 : PageOk book 261 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified262 : PageOk book 262 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified263 : PageOk book 263 := by
  exact page_ok _ _ (by decide +kernel)

theorem segment43 : Checked book 258 264 :=
  (Checked.join (Checked.join (Checked.join (Checked.one verified258) (Checked.one verified259)) (Checked.join (Checked.one verified260) (Checked.one verified261))) (Checked.join (Checked.one verified262) (Checked.one verified263)))

end Shellsort.Data
