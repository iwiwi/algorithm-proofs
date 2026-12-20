module

public import Shellsort.Tests.V78
public import Shellsort.Tests.V79
public import Shellsort.Tests.V80

@[expose] public section
namespace Shellsort.Data
open Grid

theorem data_ok : Certificate book :=
  certificate atZero atFull
    (Checked.join
      (Checked.join
      (Checked.join
      (Checked.join
      (Checked.join
      (Checked.join
      (Checked.join segment00 segment01)
      (Checked.join segment02 segment03))
      (Checked.join
      (Checked.join segment04 segment05)
      (Checked.join segment06 segment07)))
      (Checked.join
      (Checked.join
      (Checked.join segment08 segment09)
      (Checked.join segment10 segment11))
      (Checked.join
      (Checked.join segment12 segment13)
      (Checked.join segment14 segment15))))
      (Checked.join
      (Checked.join
      (Checked.join
      (Checked.join segment16 segment17)
      (Checked.join segment18 segment19))
      (Checked.join
      (Checked.join segment20 segment21)
      (Checked.join segment22 segment23)))
      (Checked.join
      (Checked.join
      (Checked.join segment24 segment25)
      (Checked.join segment26 segment27))
      (Checked.join
      (Checked.join segment28 segment29)
      (Checked.join segment30 segment31)))))
      (Checked.join
      (Checked.join
      (Checked.join
      (Checked.join
      (Checked.join segment32 segment33)
      (Checked.join segment34 segment35))
      (Checked.join
      (Checked.join segment36 segment37)
      (Checked.join segment38 segment39)))
      (Checked.join
      (Checked.join
      (Checked.join segment40 segment41)
      (Checked.join segment42 segment43))
      (Checked.join
      (Checked.join segment44 segment45)
      (Checked.join segment46 segment47))))
      (Checked.join
      (Checked.join
      (Checked.join
      (Checked.join segment48 segment49)
      (Checked.join segment50 segment51))
      (Checked.join
      (Checked.join segment52 segment53)
      (Checked.join segment54 segment55)))
      (Checked.join
      (Checked.join
      (Checked.join segment56 segment57)
      (Checked.join segment58 segment59))
      (Checked.join
      (Checked.join segment60 segment61)
      (Checked.join segment62 segment63))))))
      (Checked.join
      (Checked.join
      (Checked.join
      (Checked.join
      (Checked.join segment64 segment65)
      (Checked.join segment66 segment67))
      (Checked.join
      (Checked.join segment68 segment69)
      (Checked.join segment70 segment71)))
      (Checked.join
      (Checked.join
      (Checked.join segment72 segment73)
      (Checked.join segment74 segment75))
      (Checked.join
      (Checked.join segment76 segment77)
      (Checked.join segment78 segment79)))) segment80))

end Shellsort.Data
