module

public import Shellsort.Blocks.B56
public import Shellsort.Blocks.B57
public import Shellsort.Blocks.B58
public import Shellsort.Blocks.B59

@[expose] public section
namespace Shellsort.Blocks
open Codes

theorem first : Covered 0 10170484654080 :=
  (Covered.join
    (Covered.join
    (Covered.join
    (Covered.join block0 block1)
    (Covered.join block2 block3))
    (Covered.join
    (Covered.join block4 block5)
    (Covered.join block6 block7)))
    (Covered.join
    (Covered.join
    (Covered.join block8 block9)
    (Covered.join block10 block11)) block12))

theorem last : Covered 10170484654082 70368744177664 :=
  (Covered.join
    (Covered.join
    (Covered.join
    (Covered.join
    (Covered.join
    (Covered.join block13 block14)
    (Covered.join block15 block16))
    (Covered.join
    (Covered.join block17 block18)
    (Covered.join block19 block20)))
    (Covered.join
    (Covered.join
    (Covered.join block21 block22)
    (Covered.join block23 block24))
    (Covered.join
    (Covered.join block25 block26)
    (Covered.join block27 block28))))
    (Covered.join
    (Covered.join
    (Covered.join
    (Covered.join block29 block30)
    (Covered.join block31 block32))
    (Covered.join
    (Covered.join block33 block34)
    (Covered.join block35 block36)))
    (Covered.join
    (Covered.join
    (Covered.join block37 block38)
    (Covered.join block39 block40))
    (Covered.join
    (Covered.join block41 block42)
    (Covered.join block43 block44)))))
    (Covered.join
    (Covered.join
    (Covered.join
    (Covered.join block45 block46)
    (Covered.join block47 block48))
    (Covered.join
    (Covered.join block49 block50)
    (Covered.join block51 block52)))
    (Covered.join
    (Covered.join
    (Covered.join block53 block54)
    (Covered.join block55 block56))
    (Covered.join
    (Covered.join block57 block58) block59))))

end Shellsort.Blocks
