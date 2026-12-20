module

public import Shellsort.Tests.V71

@[expose] public section
namespace Shellsort.Data
open Grid

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

theorem verified444 : PageOk book 444 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified445 : PageOk book 445 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified446 : PageOk book 446 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified447 : PageOk book 447 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified448 : PageOk book 448 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified449 : PageOk book 449 := by
  exact page_ok _ _ (by decide +kernel)

theorem segment74 : Checked book 444 450 :=
  (Checked.join (Checked.join (Checked.join (Checked.one verified444) (Checked.one verified445)) (Checked.join (Checked.one verified446) (Checked.one verified447))) (Checked.join (Checked.one verified448) (Checked.one verified449)))

end Shellsort.Data
