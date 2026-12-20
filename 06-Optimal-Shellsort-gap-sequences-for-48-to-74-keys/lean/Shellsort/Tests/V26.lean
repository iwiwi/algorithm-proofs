module

public import Shellsort.Tests.V23

@[expose] public section
namespace Shellsort.Data
open Grid

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

theorem verified156 : PageOk book 156 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified157 : PageOk book 157 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified158 : PageOk book 158 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified159 : PageOk book 159 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified160 : PageOk book 160 := by
  exact page_ok _ _ (by decide +kernel)

theorem verified161 : PageOk book 161 := by
  exact page_ok _ _ (by decide +kernel)

theorem segment26 : Checked book 156 162 :=
  (Checked.join (Checked.join (Checked.join (Checked.one verified156) (Checked.one verified157)) (Checked.join (Checked.one verified158) (Checked.one verified159))) (Checked.join (Checked.one verified160) (Checked.one verified161)))

end Shellsort.Data
