module

public import Coord.Certificate

/-! Exact certificate for poolR, 11 closed rectangles. -/
@[expose] public section
namespace Cells.Local

def poolR : Test :=
  ⟨⟨0, 0, (189 / 500), (311 / 500), 0⟩,
   ⟨0, 1, (179 / 250), (-249 / 533), 0⟩,
   ⟨(-473 / 250), 2, (54 / 125), (-498 / 533), 0⟩⟩

private def job : Cells.Task :=
  ⟨.zero, .pool,
   ⟨⟨⟨0, 0, 94088358000000000000, 154822642000000000000, 0⟩, ⟨0, 0, 0, 0, 0⟩⟩,
    ⟨⟨0, 248911000000000000000, 178220276000000000000, 0, 0⟩, ⟨0, 0, 0, 116283000000000000000, 0⟩⟩,
    ⟨⟨0, 497822000000000000000, 107529552000000000000, 0, 0⟩, ⟨470939612000000000000, 0, 0, 232566000000000000000, 0⟩⟩⟩⟩

set_option maxHeartbeats 0
set_option Elab.async false

private def section1 : Tree :=
  (.cutY 6500000000
    (.cutY 3250000000
    (.endAt ⟨0, 4471128, 0, 0⟩ ⟨0, 1048576, 218674253, 1117788481⟩ false)
    (.cutY 4875000000
    (.endAt ⟨0, 4471128, 0, 0⟩ ⟨0, 2621440, 1034724315, 1221827227⟩ false)
    (.endAt ⟨0, 4471128, 0, 0⟩ ⟨0, 3670016, 1221660784, 1281035763⟩ false)))
    (.cutY 9750000000
    (.cutY 8125000000
    (.cutY 7312500000
    (.endAt ⟨0, 4471128, 0, 0⟩ ⟨0, 4456448, 1270413288, 1254886388⟩ false)
    (.endAt ⟨0, 4471128, 0, 0⟩ ⟨0, 4980736, 1255466552, 1209379481⟩ true))
    (.cutY 8937500000
    (.endAt ⟨0, 4471128, 0, 0⟩ ⟨0, 5505024, 1210040435, 1132192732⟩ true)
    (.endAt ⟨0, 4471128, 0, 0⟩ ⟨0, 6029312, 1132975451, 1020749488⟩ true)))
    (.cutY 11375000000
    (.cutY 10562500000
    (.endAt ⟨0, 4471128, 0, 0⟩ ⟨0, 6553600, 1021654059, 870973475⟩ true)
    (.endAt ⟨0, 4471128, 0, 0⟩ ⟨0, 7077888, 872229499, 674938715⟩ true))
    (.cutY 12187500000
    (.endAt ⟨0, 4471128, 0, 0⟩ ⟨0, 7602176, 677355129, 417132811⟩ true)
    (.endAt ⟨0, 4471128, 0, 0⟩ ⟨0, 8126464, 426738186, 47912087⟩ true)))))

private theorem part1 : job.proved 6929000000 6929000000 0 13000000000 :=
  Tree.sound section1 (by decide +kernel)

private theorem whole : job.proved 6929000000 6929000000 0 13000000000 :=
  part1

theorem poolR_valid : Claim poolR .zero .pool (533 / 1000) (533 / 1000) 0 1 := by
  exact Cells.Task.to_claim whole (g:=poolR) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Cells.Local
