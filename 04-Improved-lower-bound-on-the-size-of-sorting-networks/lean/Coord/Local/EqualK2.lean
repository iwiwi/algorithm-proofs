module

public import Coord.Certificate

/-! Exact certificate for equalK2, 1 closed rectangles. -/
@[expose] public section
namespace Cells.Local

def equalK2 : Test :=
  ⟨⟨0, 1, 0, 0, 0⟩,
   ⟨(449 / 500), 0, 0, 0, 0⟩,
   ⟨(-38487 / 12500), 2, 0, 0, 0⟩⟩

private def job : Cells.Task :=
  ⟨.zero, .zero,
   ⟨⟨⟨0, 248911000000000000000, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩⟩,
    ⟨⟨223522078000000000000, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩⟩,
    ⟨⟨0, 497822000000000000000, 0, 0, 0⟩, ⟨766387012560000000000, 0, 0, 0, 0⟩⟩⟩⟩

set_option maxHeartbeats 0
set_option Elab.async false

private def section1 : Tree :=
  (.endAt ⟨0, 6257901, 0, 0⟩ ⟨0, 0, 0, 0⟩ false)

private theorem part1 : job.proved 9646000000 9750000000 0 0 :=
  Tree.sound section1 (by decide +kernel)

private theorem whole : job.proved 9646000000 9750000000 0 0 :=
  part1

theorem equalK2_valid : Claim equalK2 .zero .zero (371 / 500) (3 / 4) 0 0 := by
  exact Cells.Task.to_claim whole (g:=equalK2) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Cells.Local
