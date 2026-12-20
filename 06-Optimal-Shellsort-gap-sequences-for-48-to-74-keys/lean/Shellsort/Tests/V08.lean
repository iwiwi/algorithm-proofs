module

public import Shellsort.Tests.V05

@[expose] public section
namespace Shellsort.Data
open Grid

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

theorem verified048 : PageOk book 48 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified049 : PageOk book 49 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified050 : PageOk book 50 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified051 : PageOk book 51 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified052 : PageOk book 52 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified053 : PageOk book 53 := by
  exact page_ok _ _ (by decide +kernel)

theorem segment08 : Checked book 48 54 :=
  (Checked.join (Checked.join (Checked.join (Checked.one verified048) (Checked.one verified049)) (Checked.join (Checked.one verified050) (Checked.one verified051))) (Checked.join (Checked.one verified052) (Checked.one verified053)))

end Shellsort.Data
