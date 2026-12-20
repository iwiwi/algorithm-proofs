module

public import Shellsort.Table

@[expose] public section
namespace Shellsort.Data
open Grid

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

theorem verified000 : PageOk book 0 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified001 : PageOk book 1 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified002 : PageOk book 2 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified003 : PageOk book 3 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified004 : PageOk book 4 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified005 : PageOk book 5 := by
  exact page_ok _ _ (by decide +kernel)

theorem segment00 : Checked book 0 6 :=
  (Checked.join (Checked.join (Checked.join (Checked.one verified000) (Checked.one verified001)) (Checked.join (Checked.one verified002) (Checked.one verified003))) (Checked.join (Checked.one verified004) (Checked.one verified005)))

end Shellsort.Data
