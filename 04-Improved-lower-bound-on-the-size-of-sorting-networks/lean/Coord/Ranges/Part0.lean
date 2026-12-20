module

public import Coord.Ranges.Common

/-! Every theorem in this file is checked by kernel reduction on the natural numbers. -/
@[expose] public section
namespace Polygon

set_option Elab.async false
set_option maxHeartbeats 0

private theorem block_0 : Checked 0 4 :=
  .of_test (by decide +kernel)

private theorem block_4 : Checked 4 8 :=
  .of_test (by decide +kernel)

private theorem block_8 : Checked 8 12 :=
  .of_test (by decide +kernel)

private theorem block_12 : Checked 12 16 :=
  .of_test (by decide +kernel)

private theorem block_16 : Checked 16 20 :=
  .of_test (by decide +kernel)

private theorem block_20 : Checked 20 24 :=
  .of_test (by decide +kernel)

private theorem block_24 : Checked 24 28 :=
  .of_test (by decide +kernel)

private theorem block_28 : Checked 28 32 :=
  .of_test (by decide +kernel)

private theorem block_32 : Checked 32 36 :=
  .of_test (by decide +kernel)

private theorem block_36 : Checked 36 40 :=
  .of_test (by decide +kernel)

private theorem block_40 : Checked 40 44 :=
  .of_test (by decide +kernel)

private theorem block_44 : Checked 44 48 :=
  .of_test (by decide +kernel)

private theorem block_48 : Checked 48 52 :=
  .of_test (by decide +kernel)

private theorem block_52 : Checked 52 56 :=
  .of_test (by decide +kernel)

private theorem block_56 : Checked 56 60 :=
  .of_test (by decide +kernel)

private theorem block_60 : Checked 60 64 :=
  .of_test (by decide +kernel)

private theorem block_64 : Checked 64 68 :=
  .of_test (by decide +kernel)

private theorem block_68 : Checked 68 72 :=
  .of_test (by decide +kernel)

private theorem block_72 : Checked 72 76 :=
  .of_test (by decide +kernel)

private theorem block_76 : Checked 76 80 :=
  .of_test (by decide +kernel)

private theorem block_80 : Checked 80 84 :=
  .of_test (by decide +kernel)

private theorem block_84 : Checked 84 88 :=
  .of_test (by decide +kernel)

private theorem block_88 : Checked 88 92 :=
  .of_test (by decide +kernel)

private theorem block_92 : Checked 92 96 :=
  .of_test (by decide +kernel)

private theorem block_96 : Checked 96 100 :=
  .of_test (by decide +kernel)

private theorem block_100 : Checked 100 104 :=
  .of_test (by decide +kernel)

private theorem block_104 : Checked 104 108 :=
  .of_test (by decide +kernel)

private theorem block_108 : Checked 108 112 :=
  .of_test (by decide +kernel)

private theorem block_112 : Checked 112 116 :=
  .of_test (by decide +kernel)

private theorem block_116 : Checked 116 120 :=
  .of_test (by decide +kernel)

private theorem block_120 : Checked 120 124 :=
  .of_test (by decide +kernel)

private theorem block_124 : Checked 124 128 :=
  .of_test (by decide +kernel)

private theorem block_128 : Checked 128 132 :=
  .of_test (by decide +kernel)

private theorem block_132 : Checked 132 136 :=
  .of_test (by decide +kernel)

private theorem block_136 : Checked 136 140 :=
  .of_test (by decide +kernel)

theorem portion_0 : Checked 0 140 :=
  (.join (.join (.join (.join (.join block_0 block_4) (.join block_8 block_12)) (.join (.join block_16 block_20) (.join block_24 block_28))) (.join (.join (.join block_32 block_36) (.join block_40 block_44)) (.join (.join block_48 block_52) (.join block_56 (.join block_60 block_64))))) (.join (.join (.join (.join block_68 block_72) (.join block_76 block_80)) (.join (.join block_84 block_88) (.join block_92 (.join block_96 block_100)))) (.join (.join (.join block_104 block_108) (.join block_112 block_116)) (.join (.join block_120 block_124) (.join block_128 (.join block_132 block_136))))))

end Polygon
