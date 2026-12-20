module

public import Shellsort.Tests.V00

@[expose] public section
namespace Shellsort.Data
open Grid

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

theorem verified018 : PageOk book 18 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified019 : PageOk book 19 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified020 : PageOk book 20 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified021 : PageOk book 21 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified022 : PageOk book 22 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified023 : PageOk book 23 := by
  exact page_ok _ _ (by decide +kernel)

theorem segment03 : Checked book 18 24 :=
  (Checked.join (Checked.join (Checked.join (Checked.one verified018) (Checked.one verified019)) (Checked.join (Checked.one verified020) (Checked.one verified021))) (Checked.join (Checked.one verified022) (Checked.one verified023)))

end Shellsort.Data
