module

public import Shellsort.Tests.V27

@[expose] public section
namespace Shellsort.Data
open Grid

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

theorem verified180 : PageOk book 180 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified181 : PageOk book 181 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified182 : PageOk book 182 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified183 : PageOk book 183 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified184 : PageOk book 184 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified185 : PageOk book 185 := by
  exact page_ok _ _ (by decide +kernel)

theorem segment30 : Checked book 180 186 :=
  (Checked.join (Checked.join (Checked.join (Checked.one verified180) (Checked.one verified181)) (Checked.join (Checked.one verified182) (Checked.one verified183))) (Checked.join (Checked.one verified184) (Checked.one verified185)))

end Shellsort.Data
