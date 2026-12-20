module

public import Shellsort.Tests.V04

@[expose] public section
namespace Shellsort.Data
open Grid

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

theorem verified042 : PageOk book 42 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified043 : PageOk book 43 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified044 : PageOk book 44 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified045 : PageOk book 45 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified046 : PageOk book 46 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified047 : PageOk book 47 := by
  exact page_ok _ _ (by decide +kernel)

theorem segment07 : Checked book 42 48 :=
  (Checked.join (Checked.join (Checked.join (Checked.one verified042) (Checked.one verified043)) (Checked.join (Checked.one verified044) (Checked.one verified045))) (Checked.join (Checked.one verified046) (Checked.one verified047)))

end Shellsort.Data
