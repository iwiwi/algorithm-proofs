module

public import Interval.CensusCall

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

namespace Census

open Format (labeling totals Representation Trace Fields)

/-- Online exact interval scheduling with automatically issued handles.
For each call the same bank sequence and host trail serve all encoded
fields from entry through delivery. Prefixes, temporaries, reservations
and both sides of evacuation are included in the space guarantee.
The aggregate counts the replies and the release of the final state. -/
theorem scheduler (n : Nat) (pos : 0 < n) (d : List (Online.Span τ))
    (es : List (Online.Request τ)) (size : d.length ≤ n)
    (legal : Online.Admissible n (Online.initial d) (Online.initPool d) es) :
    let w := Eval.byCapacity n pos
    let r := Online.start w d
    let u := Online.usage w r es
    let x := totals w (.start (Online.initial d)) r (labeling d.length) es
    (Online.initial d).map Job.key = List.range d.length ∧
    (Online.initial d).map (Online.endpoints (τ:=τ)) = d ∧
    Online.Checks w (Online.initial d) r es ∧
    Trace w (Registers.canonical n pos) (.start (Online.initial d)) r (labeling d.length) es ∧
    History w (Registers.canonical n pos) (.start (Online.initial d)) r (labeling d.length) es ∧
    Representation τ ∧ Fields w r es ∧ Layout.Fixed n ∧
    Registers.Arithmetic (Registers.scale w (Registers.canonical n pos)) ∧
    Registers.span n < 2^Registers.bits n ∧
    x.acquired = x.released + u.disposal ∧
    x.steps + 2*x.acquired = u.work + u.disposal ∧
    u.work + u.disposal ≤
      Device.limit*(n.log2+2)*(d.length+1) + Device.limit*(n.log2+2)^3*es.length +
        (2*d.length+3) + 4*es.length ∧
    u.peak ≤ 8*Device.limit*n := by
  obtain ⟨k,p,c,t,r,f,l,a,b,x,y,work,peak⟩ := Format.scheduler n pos d es size legal
  exact ⟨k,p,c,t,history t,r,f,l,a,b,x,y,work,peak⟩

end Census
end Engine
end Interval.Live
