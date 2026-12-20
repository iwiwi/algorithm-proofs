module

public import Shellsort.Table

@[expose] public section
namespace Shellsort.Data
open Grid

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

theorem verified012 : PageOk book 12 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified013 : PageOk book 13 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified014 : PageOk book 14 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified015 : PageOk book 15 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified016 : PageOk book 16 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified017 : PageOk book 17 := by
  exact page_ok _ _ (by decide +kernel)

theorem segment02 : Checked book 12 18 :=
  (Checked.join (Checked.join (Checked.join (Checked.one verified012) (Checked.one verified013)) (Checked.join (Checked.one verified014) (Checked.one verified015))) (Checked.join (Checked.one verified016) (Checked.one verified017)))

end Shellsort.Data
