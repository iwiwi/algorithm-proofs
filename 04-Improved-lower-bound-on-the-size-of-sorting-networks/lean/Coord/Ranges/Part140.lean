module

public import Coord.Ranges.Common

/-! Every theorem in this file is checked by kernel reduction on the natural numbers. -/
@[expose] public section
namespace Polygon

set_option Elab.async false
set_option maxHeartbeats 0

private theorem block_140 : Checked 140 144 :=
  .of_test (by decide +kernel)

private theorem block_144 : Checked 144 148 :=
  .of_test (by decide +kernel)

private theorem block_148 : Checked 148 152 :=
  .of_test (by decide +kernel)

private theorem block_152 : Checked 152 156 :=
  .of_test (by decide +kernel)

private theorem block_156 : Checked 156 160 :=
  .of_test (by decide +kernel)

private theorem block_160 : Checked 160 164 :=
  .of_test (by decide +kernel)

private theorem block_164 : Checked 164 168 :=
  .of_test (by decide +kernel)

private theorem block_168 : Checked 168 172 :=
  .of_test (by decide +kernel)

private theorem block_172 : Checked 172 176 :=
  .of_test (by decide +kernel)

private theorem block_176 : Checked 176 180 :=
  .of_test (by decide +kernel)

private theorem block_180 : Checked 180 184 :=
  .of_test (by decide +kernel)

private theorem block_184 : Checked 184 188 :=
  .of_test (by decide +kernel)

private theorem block_188 : Checked 188 192 :=
  .of_test (by decide +kernel)

private theorem block_192 : Checked 192 196 :=
  .of_test (by decide +kernel)

private theorem block_196 : Checked 196 200 :=
  .of_test (by decide +kernel)

private theorem block_200 : Checked 200 204 :=
  .of_test (by decide +kernel)

private theorem block_204 : Checked 204 208 :=
  .of_test (by decide +kernel)

private theorem block_208 : Checked 208 212 :=
  .of_test (by decide +kernel)

private theorem block_212 : Checked 212 216 :=
  .of_test (by decide +kernel)

private theorem block_216 : Checked 216 220 :=
  .of_test (by decide +kernel)

private theorem block_220 : Checked 220 224 :=
  .of_test (by decide +kernel)

private theorem block_224 : Checked 224 228 :=
  .of_test (by decide +kernel)

private theorem block_228 : Checked 228 232 :=
  .of_test (by decide +kernel)

private theorem block_232 : Checked 232 236 :=
  .of_test (by decide +kernel)

private theorem block_236 : Checked 236 240 :=
  .of_test (by decide +kernel)

private theorem block_240 : Checked 240 244 :=
  .of_test (by decide +kernel)

private theorem block_244 : Checked 244 248 :=
  .of_test (by decide +kernel)

private theorem block_248 : Checked 248 252 :=
  .of_test (by decide +kernel)

private theorem block_252 : Checked 252 256 :=
  .of_test (by decide +kernel)

private theorem block_256 : Checked 256 260 :=
  .of_test (by decide +kernel)

private theorem block_260 : Checked 260 264 :=
  .of_test (by decide +kernel)

private theorem block_264 : Checked 264 268 :=
  .of_test (by decide +kernel)

private theorem block_268 : Checked 268 272 :=
  .of_test (by decide +kernel)

private theorem block_272 : Checked 272 276 :=
  .of_test (by decide +kernel)

private theorem block_276 : Checked 276 280 :=
  .of_test (by decide +kernel)

private theorem block_280 : Checked 280 284 :=
  .of_test (by decide +kernel)

private theorem block_284 : Checked 284 288 :=
  .of_test (by decide +kernel)

private theorem block_288 : Checked 288 292 :=
  .of_test (by decide +kernel)

private theorem block_292 : Checked 292 296 :=
  .of_test (by decide +kernel)

private theorem block_296 : Checked 296 300 :=
  .of_test (by decide +kernel)

theorem portion_140 : Checked 140 300 :=
  (.join (.join (.join (.join (.join block_140 block_144) (.join block_148 (.join block_152 block_156))) (.join (.join block_160 block_164) (.join block_168 (.join block_172 block_176)))) (.join (.join (.join block_180 block_184) (.join block_188 (.join block_192 block_196))) (.join (.join block_200 block_204) (.join block_208 (.join block_212 block_216))))) (.join (.join (.join (.join block_220 block_224) (.join block_228 (.join block_232 block_236))) (.join (.join block_240 block_244) (.join block_248 (.join block_252 block_256)))) (.join (.join (.join block_260 block_264) (.join block_268 (.join block_272 block_276))) (.join (.join block_280 block_284) (.join block_288 (.join block_292 block_296))))))

end Polygon
