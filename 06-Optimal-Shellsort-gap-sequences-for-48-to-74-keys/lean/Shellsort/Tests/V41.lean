module

public import Shellsort.Tests.V38

@[expose] public section
namespace Shellsort.Data
open Grid

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

theorem verified246 : PageOk book 246 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified247 : PageOk book 247 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified248 : PageOk book 248 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified249 : PageOk book 249 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified250 : PageOk book 250 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified251 : PageOk book 251 := by
  exact page_ok _ _ (by decide +kernel)

theorem segment41 : Checked book 246 252 :=
  (Checked.join (Checked.join (Checked.join (Checked.one verified246) (Checked.one verified247)) (Checked.join (Checked.one verified248) (Checked.one verified249))) (Checked.join (Checked.one verified250) (Checked.one verified251)))

end Shellsort.Data
