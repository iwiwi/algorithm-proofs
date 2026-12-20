module

public import Shellsort.Table

@[expose] public section
namespace Shellsort.Data
open Grid

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

theorem verified006 : PageOk book 6 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified007 : PageOk book 7 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified008 : PageOk book 8 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified009 : PageOk book 9 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified010 : PageOk book 10 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified011 : PageOk book 11 := by
  exact page_ok _ _ (by decide +kernel)

theorem segment01 : Checked book 6 12 :=
  (Checked.join (Checked.join (Checked.join (Checked.one verified006) (Checked.one verified007)) (Checked.join (Checked.one verified008) (Checked.one verified009))) (Checked.join (Checked.one verified010) (Checked.one verified011)))

end Shellsort.Data
