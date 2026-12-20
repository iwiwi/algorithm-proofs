module

public import Coord.Ranges.Common

/-! Every theorem in this file is checked by kernel reduction on the natural numbers. -/
@[expose] public section
namespace Polygon

set_option Elab.async false
set_option maxHeartbeats 0

private theorem block_300 : Checked 300 304 :=
  .of_test (by decide +kernel)

private theorem block_304 : Checked 304 308 :=
  .of_test (by decide +kernel)

private theorem block_308 : Checked 308 312 :=
  .of_test (by decide +kernel)

private theorem block_312 : Checked 312 316 :=
  .of_test (by decide +kernel)

private theorem block_316 : Checked 316 320 :=
  .of_test (by decide +kernel)

private theorem block_320 : Checked 320 324 :=
  .of_test (by decide +kernel)

private theorem block_324 : Checked 324 328 :=
  .of_test (by decide +kernel)

private theorem block_328 : Checked 328 332 :=
  .of_test (by decide +kernel)

private theorem block_332 : Checked 332 336 :=
  .of_test (by decide +kernel)

private theorem block_336 : Checked 336 340 :=
  .of_test (by decide +kernel)

private theorem block_340 : Checked 340 344 :=
  .of_test (by decide +kernel)

private theorem block_344 : Checked 344 348 :=
  .of_test (by decide +kernel)

private theorem block_348 : Checked 348 352 :=
  .of_test (by decide +kernel)

private theorem block_352 : Checked 352 356 :=
  .of_test (by decide +kernel)

private theorem block_356 : Checked 356 360 :=
  .of_test (by decide +kernel)

private theorem block_360 : Checked 360 364 :=
  .of_test (by decide +kernel)

private theorem block_364 : Checked 364 368 :=
  .of_test (by decide +kernel)

private theorem block_368 : Checked 368 372 :=
  .of_test (by decide +kernel)

private theorem block_372 : Checked 372 376 :=
  .of_test (by decide +kernel)

private theorem block_376 : Checked 376 380 :=
  .of_test (by decide +kernel)

private theorem block_380 : Checked 380 384 :=
  .of_test (by decide +kernel)

private theorem block_384 : Checked 384 388 :=
  .of_test (by decide +kernel)

private theorem block_388 : Checked 388 392 :=
  .of_test (by decide +kernel)

private theorem block_392 : Checked 392 396 :=
  .of_test (by decide +kernel)

private theorem block_396 : Checked 396 400 :=
  .of_test (by decide +kernel)

private theorem block_400 : Checked 400 404 :=
  .of_test (by decide +kernel)

private theorem block_404 : Checked 404 408 :=
  .of_test (by decide +kernel)

private theorem block_408 : Checked 408 412 :=
  .of_test (by decide +kernel)

private theorem block_412 : Checked 412 416 :=
  .of_test (by decide +kernel)

private theorem block_416 : Checked 416 420 :=
  .of_test (by decide +kernel)

private theorem block_420 : Checked 420 424 :=
  .of_test (by decide +kernel)

private theorem block_424 : Checked 424 428 :=
  .of_test (by decide +kernel)

private theorem block_428 : Checked 428 432 :=
  .of_test (by decide +kernel)

private theorem block_432 : Checked 432 436 :=
  .of_test (by decide +kernel)

private theorem block_436 : Checked 436 440 :=
  .of_test (by decide +kernel)

private theorem block_440 : Checked 440 444 :=
  .of_test (by decide +kernel)

private theorem block_444 : Checked 444 448 :=
  .of_test (by decide +kernel)

private theorem block_448 : Checked 448 452 :=
  .of_test (by decide +kernel)

private theorem block_452 : Checked 452 456 :=
  .of_test (by decide +kernel)

private theorem block_456 : Checked 456 460 :=
  .of_test (by decide +kernel)

private theorem block_460 : Checked 460 464 :=
  .of_test (by decide +kernel)

private theorem block_464 : Checked 464 468 :=
  .of_test (by decide +kernel)

private theorem block_468 : Checked 468 472 :=
  .of_test (by decide +kernel)

private theorem block_472 : Checked 472 476 :=
  .of_test (by decide +kernel)

private theorem block_476 : Checked 476 480 :=
  .of_test (by decide +kernel)

theorem portion_300 : Checked 300 480 :=
  (.join (.join (.join (.join (.join block_300 block_304) (.join block_308 (.join block_312 block_316))) (.join (.join block_320 (.join block_324 block_328)) (.join block_332 (.join block_336 block_340)))) (.join (.join (.join block_344 block_348) (.join block_352 (.join block_356 block_360))) (.join (.join block_364 (.join block_368 block_372)) (.join block_376 (.join block_380 block_384))))) (.join (.join (.join (.join block_388 block_392) (.join block_396 (.join block_400 block_404))) (.join (.join block_408 (.join block_412 block_416)) (.join block_420 (.join block_424 block_428)))) (.join (.join (.join block_432 (.join block_436 block_440)) (.join block_444 (.join block_448 block_452))) (.join (.join block_456 (.join block_460 block_464)) (.join block_468 (.join block_472 block_476))))))

end Polygon
