module

public import Shellsort.Tests.V13

@[expose] public section
namespace Shellsort.Data
open Grid

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

theorem verified096 : PageOk book 96 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified097 : PageOk book 97 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified098 : PageOk book 98 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified099 : PageOk book 99 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified100 : PageOk book 100 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified101 : PageOk book 101 := by
  exact page_ok _ _ (by decide +kernel)

theorem segment16 : Checked book 96 102 :=
  (Checked.join (Checked.join (Checked.join (Checked.one verified096) (Checked.one verified097)) (Checked.join (Checked.one verified098) (Checked.one verified099))) (Checked.join (Checked.one verified100) (Checked.one verified101)))

end Shellsort.Data
