module

public import Shellsort.Tests.V52

@[expose] public section
namespace Shellsort.Data
open Grid

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

theorem verified330 : PageOk book 330 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified331 : PageOk book 331 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified332 : PageOk book 332 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified333 : PageOk book 333 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified334 : PageOk book 334 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified335 : PageOk book 335 := by
  exact page_ok _ _ (by decide +kernel)

theorem segment55 : Checked book 330 336 :=
  (Checked.join (Checked.join (Checked.join (Checked.one verified330) (Checked.one verified331)) (Checked.join (Checked.one verified332) (Checked.one verified333))) (Checked.join (Checked.one verified334) (Checked.one verified335)))

end Shellsort.Data
