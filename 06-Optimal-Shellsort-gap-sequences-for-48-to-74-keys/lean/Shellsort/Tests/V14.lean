module

public import Shellsort.Tests.V11

@[expose] public section
namespace Shellsort.Data
open Grid

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

theorem verified084 : PageOk book 84 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified085 : PageOk book 85 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified086 : PageOk book 86 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified087 : PageOk book 87 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified088 : PageOk book 88 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified089 : PageOk book 89 := by
  exact page_ok _ _ (by decide +kernel)

theorem segment14 : Checked book 84 90 :=
  (Checked.join (Checked.join (Checked.join (Checked.one verified084) (Checked.one verified085)) (Checked.join (Checked.one verified086) (Checked.one verified087))) (Checked.join (Checked.one verified088) (Checked.one verified089)))

end Shellsort.Data
