module

public import Shellsort.Tests.V28

@[expose] public section
namespace Shellsort.Data
open Grid

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

theorem verified186 : PageOk book 186 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified187 : PageOk book 187 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified188 : PageOk book 188 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified189 : PageOk book 189 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified190 : PageOk book 190 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified191 : PageOk book 191 := by
  exact page_ok _ _ (by decide +kernel)

theorem segment31 : Checked book 186 192 :=
  (Checked.join (Checked.join (Checked.join (Checked.one verified186) (Checked.one verified187)) (Checked.join (Checked.one verified188) (Checked.one verified189))) (Checked.join (Checked.one verified190) (Checked.one verified191)))

end Shellsort.Data
