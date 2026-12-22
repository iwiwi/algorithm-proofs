module

public import Interval.CensusMove

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

namespace Census

variable {a d : Port}

attribute [local simp] request frame result

end Census
end Engine
end Interval.Live
