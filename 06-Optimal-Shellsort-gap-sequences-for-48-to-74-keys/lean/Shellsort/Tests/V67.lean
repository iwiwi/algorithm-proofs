module

public import Shellsort.Tests.V64

@[expose] public section
namespace Shellsort.Data
open Grid

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

theorem verified402 : PageOk book 402 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified403 : PageOk book 403 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified404 : PageOk book 404 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified405 : PageOk book 405 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified406 : PageOk book 406 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified407 : PageOk book 407 := by
  exact page_ok _ _ (by decide +kernel)

theorem segment67 : Checked book 402 408 :=
  (Checked.join (Checked.join (Checked.join (Checked.one verified402) (Checked.one verified403)) (Checked.join (Checked.one verified404) (Checked.one verified405))) (Checked.join (Checked.one verified406) (Checked.one verified407)))

end Shellsort.Data
