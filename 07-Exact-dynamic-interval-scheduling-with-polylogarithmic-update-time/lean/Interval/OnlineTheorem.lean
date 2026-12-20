module

public import Interval.OnlineFollow

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

namespace Online

def budget (n m t : Nat) := Layout.budget n m t + (2*m+3) + 4*t

/-- The public service. Jobs at opening get positional handles. An
insert returns a fresh live handle. Every answer, including the initial
one, comes from the measured worker. The bound pays for the run, all
intermediate calls and final disposal, for every legal request stream. -/
theorem scheduler (n : Nat) (pos : 0 < n) (data : List (Span τ))
    (es : List (Request τ)) (size : data.length ≤ n)
    (input : Admissible n (initial data) (initPool data) es) :
    let w := Eval.byCapacity n pos
    let r := start w data
    let u := usage w r es
    (initial data).map Job.key = List.range data.length ∧
    (initial data).map (endpoints (τ:=τ)) = data ∧
    Checks w (initial data) r es ∧
    Driven w (Registers.canonical n pos) (.start (initial data)) r es ∧
    u.work + u.disposal ≤ budget n data.length es.length ∧
    u.peak ≤ Layout.words n ∧
    Layout.Fixed n ∧ Registers.Arithmetic (Registers.scale w (Registers.canonical n pos)) ∧
    Registers.span n < 2^Registers.bits n := by
  have reg := opening size
  obtain ⟨fixed,num,bit,z,_,v,_,_,_,cost⟩ := Layout.scheduler n pos (initial data)
    (script (initPool data) es) reg.valid (legal reg input)
  obtain ⟨checks,driven,peak,time⟩ := follow
    (open_link (w:=Eval.byCapacity n pos) (data:=data) size) reg input z v
  obtain ⟨keys,coords,len⟩ := indexed data
  refine ⟨keys,coords,checks,driven,Nat.le_trans time ?_,peak,fixed,num,bit⟩
  rw [len,length_script] at cost
  exact Nat.add_le_add_right (Nat.add_le_add_right cost _) _

end Online
end Engine
end Interval.Live
