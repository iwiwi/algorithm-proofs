module

public import Coord.Ranges.Common

/-! Every theorem in this file is checked by kernel reduction on the natural numbers. -/
@[expose] public section
namespace Polygon

set_option Elab.async false
set_option maxHeartbeats 0

private theorem block_480 : Checked 480 484 :=
  .of_test (by decide +kernel)

private theorem block_484 : Checked 484 488 :=
  .of_test (by decide +kernel)

private theorem block_488 : Checked 488 492 :=
  .of_test (by decide +kernel)

private theorem block_492 : Checked 492 496 :=
  .of_test (by decide +kernel)

private theorem block_496 : Checked 496 500 :=
  .of_test (by decide +kernel)

private theorem block_500 : Checked 500 504 :=
  .of_test (by decide +kernel)

private theorem block_504 : Checked 504 508 :=
  .of_test (by decide +kernel)

private theorem block_508 : Checked 508 512 :=
  .of_test (by decide +kernel)

private theorem block_512 : Checked 512 516 :=
  .of_test (by decide +kernel)

private theorem block_516 : Checked 516 520 :=
  .of_test (by decide +kernel)

private theorem block_520 : Checked 520 524 :=
  .of_test (by decide +kernel)

private theorem block_524 : Checked 524 528 :=
  .of_test (by decide +kernel)

private theorem block_528 : Checked 528 532 :=
  .of_test (by decide +kernel)

private theorem block_532 : Checked 532 536 :=
  .of_test (by decide +kernel)

private theorem block_536 : Checked 536 540 :=
  .of_test (by decide +kernel)

private theorem block_540 : Checked 540 544 :=
  .of_test (by decide +kernel)

private theorem block_544 : Checked 544 548 :=
  .of_test (by decide +kernel)

private theorem block_548 : Checked 548 552 :=
  .of_test (by decide +kernel)

private theorem block_552 : Checked 552 556 :=
  .of_test (by decide +kernel)

private theorem block_556 : Checked 556 560 :=
  .of_test (by decide +kernel)

private theorem block_560 : Checked 560 564 :=
  .of_test (by decide +kernel)

private theorem block_564 : Checked 564 568 :=
  .of_test (by decide +kernel)

private theorem block_568 : Checked 568 572 :=
  .of_test (by decide +kernel)

private theorem block_572 : Checked 572 576 :=
  .of_test (by decide +kernel)

private theorem block_576 : Checked 576 580 :=
  .of_test (by decide +kernel)

private theorem block_580 : Checked 580 584 :=
  .of_test (by decide +kernel)

private theorem block_584 : Checked 584 588 :=
  .of_test (by decide +kernel)

private theorem block_588 : Checked 588 592 :=
  .of_test (by decide +kernel)

private theorem block_592 : Checked 592 596 :=
  .of_test (by decide +kernel)

private theorem block_596 : Checked 596 600 :=
  .of_test (by decide +kernel)

private theorem block_600 : Checked 600 604 :=
  .of_test (by decide +kernel)

private theorem block_604 : Checked 604 608 :=
  .of_test (by decide +kernel)

private theorem block_608 : Checked 608 612 :=
  .of_test (by decide +kernel)

private theorem block_612 : Checked 612 616 :=
  .of_test (by decide +kernel)

private theorem block_616 : Checked 616 620 :=
  .of_test (by decide +kernel)

private theorem block_620 : Checked 620 624 :=
  .of_test (by decide +kernel)

private theorem block_624 : Checked 624 628 :=
  .of_test (by decide +kernel)

private theorem block_628 : Checked 628 632 :=
  .of_test (by decide +kernel)

private theorem block_632 : Checked 632 636 :=
  .of_test (by decide +kernel)

private theorem block_636 : Checked 636 640 :=
  .of_test (by decide +kernel)

private theorem block_640 : Checked 640 644 :=
  .of_test (by decide +kernel)

private theorem block_644 : Checked 644 648 :=
  .of_test (by decide +kernel)

private theorem block_648 : Checked 648 652 :=
  .of_test (by decide +kernel)

private theorem block_652 : Checked 652 656 :=
  .of_test (by decide +kernel)

private theorem block_656 : Checked 656 660 :=
  .of_test (by decide +kernel)

private theorem block_660 : Checked 660 664 :=
  .of_test (by decide +kernel)

private theorem block_664 : Checked 664 668 :=
  .of_test (by decide +kernel)

private theorem block_668 : Checked 668 672 :=
  .of_test (by decide +kernel)

private theorem block_672 : Checked 672 676 :=
  .of_test (by decide +kernel)

private theorem block_676 : Checked 676 680 :=
  .of_test (by decide +kernel)

private theorem block_680 : Checked 680 684 :=
  .of_test (by decide +kernel)

private theorem block_684 : Checked 684 688 :=
  .of_test (by decide +kernel)

private theorem block_688 : Checked 688 690 :=
  .of_test (by decide +kernel)

theorem portion_480 : Checked 480 690 :=
  (.join (.join (.join (.join (.join block_480 (.join block_484 block_488)) (.join block_492 (.join block_496 block_500))) (.join (.join block_504 (.join block_508 block_512)) (.join (.join block_516 block_520) (.join block_524 block_528)))) (.join (.join (.join block_532 (.join block_536 block_540)) (.join block_544 (.join block_548 block_552))) (.join (.join block_556 (.join block_560 block_564)) (.join (.join block_568 block_572) (.join block_576 block_580))))) (.join (.join (.join (.join block_584 (.join block_588 block_592)) (.join block_596 (.join block_600 block_604))) (.join (.join block_608 (.join block_612 block_616)) (.join (.join block_620 block_624) (.join block_628 block_632)))) (.join (.join (.join block_636 (.join block_640 block_644)) (.join (.join block_648 block_652) (.join block_656 block_660))) (.join (.join block_664 (.join block_668 block_672)) (.join (.join block_676 block_680) (.join block_684 block_688))))))

end Polygon
