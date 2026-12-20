module

public import Coord.Certificate

/-! Exact certificate for equalK0, 1 closed rectangles. -/
@[expose] public section
namespace Cells.Local

def equalK0 : Test :=
  ⟨⟨(371 / 500), 0, 0, 0, 0⟩,
   ⟨(3 / 2), -1, 0, 0, 0⟩,
   ⟨(10163 / 12500), -4, 0, 0, 0⟩⟩

private def job : Cells.Task :=
  ⟨.zero, .zero,
   ⟨⟨⟨184691962000000000000, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩⟩,
    ⟨⟨373366500000000000000, 0, 0, 0, 0⟩, ⟨0, 248911000000000000000, 0, 0, 0⟩⟩,
    ⟨⟨202374599440000000000, 0, 0, 0, 0⟩, ⟨0, 995644000000000000000, 0, 0, 0⟩⟩⟩⟩

set_option maxHeartbeats 0
set_option Elab.async false

private def section1 : Tree :=
  (.endAt ⟨0, 4884267, 0, 0⟩ ⟨0, 0, 0, 0⟩ false)

private theorem part1 : job.proved 7312500000 7826000000 0 0 :=
  Tree.sound section1 (by decide +kernel)

private theorem whole : job.proved 7312500000 7826000000 0 0 :=
  part1

theorem equalK0_valid : Claim equalK0 .zero .zero (9 / 16) (301 / 500) 0 0 := by
  exact Cells.Task.to_claim whole (g:=equalK0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Cells.Local
