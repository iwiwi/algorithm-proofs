module

public import Shellsort.Tests.V09

@[expose] public section
namespace Shellsort.Data
open Grid

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

theorem verified072 : PageOk book 72 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified073 : PageOk book 73 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified074 : PageOk book 74 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified075 : PageOk book 75 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified076 : PageOk book 76 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified077 : PageOk book 77 := by
  exact page_ok _ _ (by decide +kernel)

theorem segment12 : Checked book 72 78 :=
  (Checked.join (Checked.join (Checked.join (Checked.one verified072) (Checked.one verified073)) (Checked.join (Checked.one verified074) (Checked.one verified075))) (Checked.join (Checked.one verified076) (Checked.one verified077)))

end Shellsort.Data
