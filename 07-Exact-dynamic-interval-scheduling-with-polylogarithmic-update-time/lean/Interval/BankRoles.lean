module

public import Interval.BankModel

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

namespace Storage

variable {a d : Port} {b c : Banks τ}

attribute [local simp] reqOK frameOK valueOK instrOK

end Storage
end Engine
end Interval.Live
