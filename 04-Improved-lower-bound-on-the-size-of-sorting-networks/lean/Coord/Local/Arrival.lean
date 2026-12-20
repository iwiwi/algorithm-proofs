module

public import Coord.Certificate

/-! Exact certificate for arrival, 20 closed rectangles. -/
@[expose] public section
namespace Cells.Local

def arrival : Test :=
  ⟨⟨0, 0, (29 / 50), 0, 0⟩,
   ⟨(267 / 1000), 0, (733 / 1000), 0, 0⟩,
   ⟨(-2113 / 2500), 0, (-4 / 25), 0, 0⟩⟩

private def job : Cells.Task :=
  ⟨.zero, .newX,
   ⟨⟨⟨0, 0, 144368380000000000000, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩⟩,
    ⟨⟨66459237000000000000, 0, 182451763000000000000, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩⟩,
    ⟨⟨0, 0, 0, 0, 0⟩, ⟨210379577200000000000, 0, 39825760000000000000, 0, 0⟩⟩⟩⟩

set_option maxHeartbeats 0
set_option Elab.async false

private def section1 : Tree :=
  (.cutY 6000000000
    (.cutY 3000000000
    (.cutY 1000000000
    (.endAt ⟨0, 0, 0, 0⟩ ⟨0, 322638, 152263392, 585977001⟩ true)
    (.cutY 2000000000
    (.endAt ⟨0, 0, 0, 0⟩ ⟨1, 967916, 574575587, 862932596⟩ true)
    (.cutY 2500000000
    (.endAt ⟨0, 0, 0, 0⟩ ⟨2, 1451874, 853880540, 966676702⟩ true)
    (.endAt ⟨0, 0, 0, 0⟩ ⟨2, 1774513, 966501436, 1062273104⟩ true))))
    (.cutY 4000000000
    (.cutY 3500000000
    (.endAt ⟨0, 0, 0, 0⟩ ⟨3, 2097152, 1062312379, 1142781335⟩ true)
    (.endAt ⟨0, 0, 0, 0⟩ ⟨3, 2419790, 1142833653, 1209841959⟩ true))
    (.cutY 5000000000
    (.cutY 4500000000
    (.endAt ⟨0, 0, 0, 0⟩ ⟨4, 2742429, 1209745554, 1263976378⟩ true)
    (.endAt ⟨0, 0, 0, 0⟩ ⟨4, 3065068, 1264076980, 1305744053⟩ true))
    (.cutY 5500000000
    (.endAt ⟨0, 0, 0, 0⟩ ⟨5, 3387707, 1305749551, 1336288486⟩ true)
    (.endAt ⟨0, 0, 0, 0⟩ ⟨5, 3710345, 1336209971, 1354949715⟩ true)))))
    (.cutY 9000000000
    (.cutY 7000000000
    (.cutY 6500000000
    (.endAt ⟨0, 0, 0, 0⟩ ⟨6, 4032984, 1355055237, 1362597998⟩ true)
    (.endAt ⟨0, 0, 0, 0⟩ ⟨6, 4355623, 1362597998, 1359145237⟩ true))
    (.cutY 8000000000
    (.cutY 7500000000
    (.endAt ⟨0, 0, 0, 0⟩ ⟨7, 4678262, 1359039715, 1344349971⟩ true)
    (.endAt ⟨0, 0, 0, 0⟩ ⟨7, 5000900, 1344428486, 1317939551⟩ true))
    (.cutY 8500000000
    (.endAt ⟨0, 0, 0, 0⟩ ⟨8, 5323539, 1317934053, 1280221980⟩ true)
    (.endAt ⟨0, 0, 0, 0⟩ ⟨8, 5646178, 1280121378, 1229845554⟩ true))))
    (.cutY 11000000000
    (.cutY 10000000000
    (.endAt ⟨0, 0, 0, 0⟩ ⟨9, 6130136, 1235299976, 1094879840⟩ true)
    (.endAt ⟨0, 0, 0, 0⟩ ⟨10, 6775414, 1096434698, 895061938⟩ true))
    (.cutY 12000000000
    (.endAt ⟨0, 0, 0, 0⟩ ⟨11, 7420691, 897752596, 615855587⟩ true)
    (.endAt ⟨0, 0, 0, 0⟩ ⟨12, 8065969, 627257001, 195523392⟩ true)))))

private theorem part1 : job.proved 0 0 0 13000000000 :=
  Tree.sound section1 (by decide +kernel)

private theorem whole : job.proved 0 0 0 13000000000 :=
  part1

theorem arrival_valid : Claim arrival .zero .newX 0 0 0 1 := by
  exact Cells.Task.to_claim whole (g:=arrival) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Cells.Local
