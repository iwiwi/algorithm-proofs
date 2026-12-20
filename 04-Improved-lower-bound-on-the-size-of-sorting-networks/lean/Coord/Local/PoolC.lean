module

public import Coord.Certificate

/-! Exact certificate for poolC, 10 closed rectangles. -/
@[expose] public section
namespace Cells.Local

def poolC : Test :=
  ⟨⟨0, 0, (279 / 500), (221 / 500), 0⟩,
   ⟨0, 1, (93 / 125), (-277 / 533), 0⟩,
   ⟨(-25831 / 10000), 3, (79 / 100), (-297707 / 266500), 0⟩⟩

private def job : Cells.Task :=
  ⟨.zero, .pool,
   ⟨⟨⟨0, 0, 138892338000000000000, 110018662000000000000, 0⟩, ⟨0, 0, 0, 0, 0⟩⟩,
    ⟨⟨0, 248911000000000000000, 185189784000000000000, 0, 0⟩, ⟨0, 0, 0, 129359000000000000000, 0⟩⟩,
    ⟨⟨0, 746733000000000000000, 196639690000000000000, 0, 0⟩, ⟨642962004100000000000, 0, 0, 278058338000000000000, 0⟩⟩⟩⟩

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
    (.endAt ⟨0, 4471128, 0, 0⟩ ⟨0, 4718592, 1282064503, 1220632045⟩ true)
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

theorem poolC_valid : Claim poolC .zero .pool (533 / 1000) (533 / 1000) 0 1 := by
  exact Cells.Task.to_claim whole (g:=poolC) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Cells.Local
