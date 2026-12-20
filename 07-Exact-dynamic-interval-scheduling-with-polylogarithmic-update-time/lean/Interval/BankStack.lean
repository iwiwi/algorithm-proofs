module

public import Interval.BankRoles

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

/- In particular a suspended frame never expects the right to
append to a superseded view. A switch cannot have a caller. -/
set_option maxHeartbeats 1000000 in
theorem through (k : Frame τ a d) (ok : frameOK b k) (mv : Shift b a c) :
    frameOK c k ∧ Shift b d c := by
  cases k with
  | boundary => exact ⟨ok,mv.upper (by decide) (by intro e; cases e)⟩
  | balanceL => exact ⟨ok,mv.upper (by decide) (by intro e; cases e)⟩
  | balanceR => exact ⟨ok,mv.upper (by decide) (by intro e; cases e)⟩
  | increase => exact ⟨ok,mv.upper (by decide) (by intro e; cases e)⟩
  | clipJoin => exact ⟨ok,mv.upper (by decide) (by intro e; cases e)⟩
  | seam => exact ⟨by rw [← mv.same rfl]; exact ok,mv.upper (by decide) (by intro e; cases e)⟩
  | cross => exact ⟨by rw [← mv.same rfl]; exact ok,mv.upper (by decide) (by intro e; cases e)⟩
  | trimmed => exact ⟨ok,mv.upper (by decide) (by intro e; cases e)⟩
  | fill => exact ⟨by rw [← mv.same rfl]; exact ok,mv.upper (by decide) (by intro e; cases e)⟩
  | dyed => exact ⟨ok,mv.upper (by decide) (by intro e; cases e)⟩
  | coat => exact ⟨ok,mv.upper (by decide) (by intro e; cases e)⟩
  | coated => exact ⟨ok,mv.upper (by decide) (by intro e; cases e)⟩
  | sampleMask => exact ⟨by rw [← mv.same rfl]; exact ok,mv.upper (by decide) (by intro e; cases e)⟩
  | selected => exact ⟨by rw [← mv.same rfl]; exact ok,mv.upper (by decide) (by intro e; cases e)⟩
  | fuseFull => exact ⟨ok,mv.upper (by decide) (by intro e; cases e)⟩
  | fuseMask => exact ⟨ok,mv.upper (by decide) (by intro e; cases e)⟩
  | sliceFull => exact ⟨ok,mv.upper (by decide) (by intro e; cases e)⟩
  | sliceMask => exact ⟨ok,mv.upper (by decide) (by intro e; cases e)⟩
  | sliceBase => exact ⟨ok,mv.upper (by decide) (by intro e; cases e)⟩
  | halfL => exact ⟨ok,mv.upper (by decide) (by intro e; cases e)⟩
  | halfR => exact ⟨ok,mv.upper (by decide) (by intro e; cases e)⟩
  | assembledL => exact ⟨ok,mv.upper (by decide) (by intro e; cases e)⟩
  | assembledR => exact ⟨ok,mv.upper (by decide) (by intro e; cases e)⟩
  | united => exact ⟨ok,mv.upper (by decide) (by intro e; cases e)⟩
  | suffix => exact ⟨by rw [← mv.same rfl]; exact ok,mv.upper (by decide) (by intro e; cases e)⟩
  | pick => exact ⟨ok,mv.upper (by decide) (by intro e; cases e)⟩
  | firstHit => exact ⟨by rw [← mv.same rfl]; exact ok,mv.upper (by decide) (by intro e; cases e)⟩
  | isSome => exact ⟨ok,mv.upper (by decide) (by intro e; cases e)⟩
  | atPoint => exact ⟨by rw [← mv.same rfl]; exact ok,mv.upper (by decide) (by intro e; cases e)⟩
  | atJob => exact ⟨ok,mv.upper (by decide) (by intro e; cases e)⟩
  | threshold => exact ⟨by rw [← mv.same rfl]; exact ok,mv.upper (by decide) (by intro e; cases e)⟩
  | later => exact ⟨ok,mv.upper (by decide) (by intro e; cases e)⟩
  | filter => exact ⟨ok,mv.upper (by decide) (by intro e; cases e)⟩
  | last => exact ⟨ok,mv.upper (by decide) (by intro e; cases e)⟩
  | probeFirst => exact ⟨by rw [← mv.same rfl]; exact ok,mv.upper (by decide) (by intro e; cases e)⟩
  | probeSecond => exact ⟨by rw [← mv.same rfl]; exact ok,mv.upper (by decide) (by intro e; cases e)⟩
  | probeHit => exact ⟨by rw [← mv.same rfl]; exact ok,mv.upper (by decide) (by intro e; cases e)⟩
  | probeValue => exact ⟨ok,mv.upper (by decide) (by intro e; cases e)⟩
  | probeL => exact ⟨by rw [← mv.same rfl]; exact ok,mv.upper (by decide) (by intro e; cases e)⟩
  | probeR => exact ⟨by rw [← mv.same rfl]; exact ok,mv.upper (by decide) (by intro e; cases e)⟩
  | both => exact ⟨by rw [← mv.same rfl]; exact ok,mv.upper (by decide) (by intro e; cases e)⟩
  | joinL => exact ⟨by rw [← mv.same rfl]; exact ok,mv.upper (by decide) (by intro e; cases e)⟩
  | joinR => exact ⟨by rw [← mv.same rfl]; exact ok,mv.upper (by decide) (by intro e; cases e)⟩
  | joinX => exact ⟨by rw [← mv.same rfl]; exact ok,mv.upper (by decide) (by intro e; cases e)⟩
  | joinY => exact ⟨by rw [← mv.same rfl]; exact ok,mv.upper (by decide) (by intro e; cases e)⟩
  | joinHit => exact ⟨by rw [← mv.same rfl]; exact ok,mv.upper (by decide) (by intro e; cases e)⟩
  | splitOn => exact ⟨ok,mv.upper (by decide) (by intro e; cases e)⟩
  | changeL => exact ⟨by rw [← mv.same rfl]; exact ok,mv.upper (by decide) (by intro e; cases e)⟩
  | changeR => exact ⟨by rw [← mv.same rfl]; exact ok,mv.upper (by decide) (by intro e; cases e)⟩
  | choice => exact ⟨by rw [← mv.same rfl]; exact ok,mv.upper (by decide) (by intro e; cases e)⟩
  | emitR => exact ⟨by rw [← mv.same rfl]; exact ok,mv.upper (by decide) (by intro e; cases e)⟩
  | emitL => exact ⟨ok,mv.upper (by decide) (by intro e; cases e)⟩
  | sendR => exact ⟨by rw [← mv.same rfl]; exact ok,mv.upper (by decide) (by intro e; cases e)⟩
  | sendL => exact ⟨ok,mv.upper (by decide) (by intro e; cases e)⟩
  | planL => exact ⟨ok,mv.upper (by decide) (by intro e; cases e)⟩
  | planR => exact ⟨ok,mv.upper (by decide) (by intro e; cases e)⟩
  | planned => exact ⟨by rw [← mv.same rfl]; exact ok,mv.upper (by decide) (by intro e; cases e)⟩
  | compiled => exact ⟨ok,mv.upper (by decide) (by intro e; cases e)⟩
  | compile => exact ⟨by rw [← mv.same rfl]; exact ok,mv.upper (by decide) (by intro e; cases e)⟩
  | cons => exact ⟨ok,mv.upper (by decide) (by intro e; cases e)⟩
  | listedL => exact ⟨by rw [← mv.same rfl]; exact ok,mv.upper (by decide) (by intro e; cases e)⟩
  | listedR => exact ⟨ok,mv.upper (by decide) (by intro e; cases e)⟩
  | partition => exact ⟨ok,mv.upper (by decide) (by intro e; cases e)⟩
  | divide => exact ⟨by rw [← mv.same rfl]; exact ok,mv.upper (by decide) (by intro e; cases e)⟩
  | madeL => exact ⟨ok,mv.upper (by decide) (by intro e; cases e)⟩
  | madeR => exact ⟨ok,mv.upper (by decide) (by intro e; cases e)⟩
  | height => exact ⟨by rw [← mv.same rfl]; exact ok,mv.upper (by decide) (by intro e; cases e)⟩
  | makeNode => exact ⟨ok,mv.upper (by decide) (by intro e; cases e)⟩
  | newHeight => exact ⟨by rw [← mv.same rfl]; exact ok,mv.upper (by decide) (by intro e; cases e)⟩
  | repaired => exact ⟨ok,mv.upper (by decide) (by intro e; cases e)⟩
  | editL => exact ⟨Sees.extend ok mv,mv.upper (by decide) (by intro e; cases e)⟩
  | editPoint => exact ⟨by rw [← mv.same rfl]; exact ok,mv.upper (by decide) (by intro e; cases e)⟩
  | editR => exact ⟨ok,mv.upper (by decide) (by intro e; cases e)⟩
  | rebuild => exact ⟨by rw [← mv.same rfl]; exact ok,mv.upper (by decide) (by intro e; cases e)⟩
  | moveL => exact ⟨ok,mv.upper (by decide) (by intro e; cases e)⟩
  | moveR => exact ⟨ok,mv.upper (by decide) (by intro e; cases e)⟩
  | sweepL => exact ⟨Sees.extend ok mv,mv.upper (by decide) (by intro e; cases e)⟩
  | sweepR => exact ⟨Sees.extend ok mv,mv.upper (by decide) (by intro e; cases e)⟩
  | collected => exact ⟨by rw [← mv.same rfl]; exact ok,mv.upper (by decide) (by intro e; cases e)⟩
  | reframed => exact ⟨ok,mv.upper (by decide) (by intro e; cases e)⟩
  | saved => exact ⟨ok,mv.upper (by decide) (by intro e; cases e)⟩
  | evacuated => exact ⟨Sees.extend ok mv,mv.upper (by decide) (by intro e; cases e)⟩
  | found => exact ⟨by rw [← mv.same rfl]; exact ok,mv.upper (by decide) (by intro e; cases e)⟩
  | popped => exact ⟨ok,mv.upper (by decide) (by intro e; cases e)⟩
  | updated => exact ⟨ok,mv.upper (by decide) (by intro e; cases e)⟩
  | carryJobs => exact ⟨by rw [← mv.same rfl]; exact ok,mv.upper (by decide) (by intro e; cases e)⟩
  | carryNext => exact ⟨by rw [← mv.same rfl]; exact ok,mv.upper (by decide) (by intro e; cases e)⟩
  | assignL => exact ⟨ok,mv.upper (by decide) (by intro e; cases e)⟩
  | assignR => exact ⟨ok,mv.upper (by decide) (by intro e; cases e)⟩
  | tabulate => exact ⟨ok,mv.upper (by decide) (by intro e; cases e)⟩
  | bisect => exact ⟨ok,mv.upper (by decide) (by intro e; cases e)⟩
  | cut => exact ⟨ok,mv.upper (by decide) (by intro e; cases e)⟩
  | sortL => exact ⟨ok,mv.upper (by decide) (by intro e; cases e)⟩
  | sortR => exact ⟨ok,mv.upper (by decide) (by intro e; cases e)⟩
  | map => exact ⟨ok,mv.upper (by decide) (by intro e; cases e)⟩
  | split => exact ⟨ok,mv.upper (by decide) (by intro e; cases e)⟩
  | select => exact ⟨ok,mv.upper (by decide) (by intro e; cases e)⟩
  | selectL => exact ⟨ok,mv.upper (by decide) (by intro e; cases e)⟩
  | selectR => exact ⟨ok,mv.upper (by decide) (by intro e; cases e)⟩
  | flatL => exact ⟨ok,mv.upper (by decide) (by intro e; cases e)⟩
  | flatR => exact ⟨ok,mv.upper (by decide) (by intro e; cases e)⟩
  | inject => exact ⟨ok,mv.upper (by decide) (by intro e; cases e)⟩
  | replaced => exact ⟨ok,mv.upper (by decide) (by intro e; cases e)⟩
  | inserted => exact ⟨ok,mv.upper (by decide) (by intro e; cases e)⟩
  | insertL => exact ⟨ok,mv.upper (by decide) (by intro e; cases e)⟩
  | insertR => exact ⟨ok,mv.upper (by decide) (by intro e; cases e)⟩
  | retire => exact ⟨ok,mv.upper (by decide) (by intro e; cases e)⟩
  | sorted => exact ⟨ok,mv.upper (by decide) (by intro e; cases e)⟩
  | keys => exact ⟨ok,mv.upper (by decide) (by intro e; cases e)⟩
  | spatial => exact ⟨ok,mv.upper (by decide) (by intro e; cases e)⟩
  | dictionary => exact ⟨ok,mv.upper (by decide) (by intro e; cases e)⟩
  | insertedAt => exact ⟨ok,mv.upper (by decide) (by intro e; cases e)⟩
  | retired => exact ⟨ok,mv.upper (by decide) (by intro e; cases e)⟩
  | assigned => exact ⟨ok,mv.upper (by decide) (by intro e; cases e)⟩
  | routed => exact ⟨by rw [← mv.same rfl]; exact ok,mv.upper (by decide) (by intro e; cases e)⟩
  | located => exact ⟨by rw [← mv.same rfl]; exact ok,mv.upper (by decide) (by intro e; cases e)⟩
  | removed => exact ⟨by rw [← mv.same rfl]; exact ok,mv.upper (by decide) (by intro e; cases e)⟩
  | ready => exact ⟨ok,mv.upper (by decide) (by intro e; cases e)⟩
  | final => exact ⟨ok,mv.upper (by decide) (by intro e; cases e)⟩
  | setup => exact ⟨by rw [← mv.same rfl]; exact ok,mv.upper (by decide) (by intro e; cases e)⟩
  | opened => exact ⟨ok,mv.upper (by decide) (by intro e; cases e)⟩
  | reset => exact ⟨by rw [← mv.same rfl]; exact ok,mv.upper (by decide) (by intro e; cases e)⟩
  | refresh => exact ⟨ok,mv.upper (by decide) (by intro e; cases e)⟩
  | width => exact ⟨ok,mv.upper (by decide) (by intro e; cases e)⟩
  | report => exact ⟨ok,mv.upper (by decide) (by intro e; cases e)⟩
  | started => exact ⟨by rw [← mv.same rfl]; exact ok,mv.upper (by decide) (by intro e; cases e)⟩
  | staged => exact ⟨by rw [← mv.same rfl]; exact ok,mv.upper (by decide) (by intro e; cases e)⟩
  | start => exact ⟨Eq.trans (mv.fixed (by intro e; cases e)).symm ok,mv.upper (by decide) (by intro e; cases e)⟩
  | settle => exact ⟨Eq.trans (mv.fixed (by intro e; cases e)).symm ok,mv.upper (by decide) (by intro e; cases e)⟩
  | install => exact ⟨Eq.trans ok (congrArg List.length (mv.fixed (by intro e; cases e))),mv.upper (by decide) (by intro e; cases e)⟩
  | finish => exact ⟨by rw [← mv.same rfl]; exact ok,mv.upper (by decide) (by intro e; cases e)⟩

theorem stack_extend {s : Stack τ .finished a} (ok : stackOK b s) (mv : Shift b a c) :
    stackOK c s ∧ Shift b .finished c := by
  induction s with
  | empty => exact ⟨trivial,mv⟩
  | more k s ih =>
    obtain ⟨v,j⟩ := through k ok.1 mv
    obtain ⟨u,p⟩ := ih ok.2 j
    exact ⟨⟨v,u⟩,p⟩

def Good (b : Banks τ) (x : Instr τ a) :=
  ∃ c, Shift b a c ∧ instrOK c x

theorem same {x : Instr τ a} (h : instrOK b x) : Good b x := ⟨b,.stay _,h⟩

def Entry (q : Req τ a) := ∀ b, reqOK b q → Good b (dispatch q)

def Return (k : Frame τ a d) := ∀ b v, frameOK b k → valueOK b a v → Good b (resume k v)

end Storage
end Engine
end Interval.Live
