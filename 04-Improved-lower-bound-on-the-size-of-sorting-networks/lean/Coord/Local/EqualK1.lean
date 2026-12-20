module

public import Coord.Certificate

/-! Exact certificate for equalK1, 1 closed rectangles. -/
@[expose] public section
namespace Cells.Local

def equalK1 : Test :=
  ⟨⟨(371 / 500), 0, 0, 0, 0⟩,
   ⟨(449 / 500), 0, 0, 0, 0⟩,
   ⟨(-19937 / 12500), 0, 0, 0, 0⟩⟩

private def job : Cells.Task :=
  ⟨.zero, .zero,
   ⟨⟨⟨184691962000000000000, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩⟩,
    ⟨⟨223522078000000000000, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩⟩,
    ⟨⟨0, 0, 0, 0, 0⟩, ⟨397003088560000000000, 0, 0, 0, 0⟩⟩⟩⟩

set_option maxHeartbeats 0
set_option Elab.async false

private def section1 : Tree :=
  (.endAt ⟨0, 5637144, 0, 0⟩ ⟨0, 0, 0, 0⟩ false)

private theorem part1 : job.proved 7826000000 9646000000 0 0 :=
  Tree.sound section1 (by decide +kernel)

private theorem whole : job.proved 7826000000 9646000000 0 0 :=
  part1

theorem equalK1_valid : Claim equalK1 .zero .zero (301 / 500) (371 / 500) 0 0 := by
  exact Cells.Task.to_claim whole (g:=equalK1) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Cells.Local
