module

public import Interval.PhysHistory

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

def meter {α : Type} (a : Op τ α) : Stamped τ α := ⟨a.mem,a.value,a.code.time⟩
def erase {α : Type} (a : Op τ α) : Built τ α := ⟨a.mem,a.value⟩

end Engine
end Interval.Live
