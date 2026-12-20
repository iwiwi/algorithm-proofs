module

public import Shellsort.Tests.V37

@[expose] public section
namespace Shellsort.Data
open Grid

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

theorem verified240 : PageOk book 240 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified241 : PageOk book 241 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified242 : PageOk book 242 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified243 : PageOk book 243 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified244 : PageOk book 244 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified245 : PageOk book 245 := by
  exact page_ok _ _ (by decide +kernel)

theorem segment40 : Checked book 240 246 :=
  (Checked.join (Checked.join (Checked.join (Checked.one verified240) (Checked.one verified241)) (Checked.join (Checked.one verified242) (Checked.one verified243))) (Checked.join (Checked.one verified244) (Checked.one verified245)))

end Shellsort.Data
