module

public import Shellsort.Tests.V39

@[expose] public section
namespace Shellsort.Data
open Grid

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

theorem verified252 : PageOk book 252 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified253 : PageOk book 253 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified254 : PageOk book 254 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified255 : PageOk book 255 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified256 : PageOk book 256 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified257 : PageOk book 257 := by
  exact page_ok _ _ (by decide +kernel)

theorem segment42 : Checked book 252 258 :=
  (Checked.join (Checked.join (Checked.join (Checked.one verified252) (Checked.one verified253)) (Checked.join (Checked.one verified254) (Checked.one verified255))) (Checked.join (Checked.one verified256) (Checked.one verified257)))

end Shellsort.Data
