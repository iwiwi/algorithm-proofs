module

public import Interval.CensusAccess

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

namespace Census

open Format (Field)
open Storage (Banks Sees)
variable {a d : Port} {b : Banks τ}
set_option maxHeartbeats 3000000

theorem req_visible (q : Req τ a) (ok : Storage.reqOK b q) :
    Contains b (request q) ((reqFields q).filter track) ∧
      Paths (Format.asked q) [] ((reqFields q).filter track) := by
  rw [req_tags]
  cases q <;> simp only [Storage.reqOK,reqTags,request,Format.asked] at * <;> census_contains

theorem frame_visible (k : Frame τ a d) (ok : Storage.frameOK b k) :
    Contains b (frame k) ((frameFields k).filter track) ∧
      Paths (Format.loan k) (Format.owner k) ((frameFields k).filter track) := by
  rw [frame_tags]
  cases k <;> simp only [Storage.frameOK,frameTags,frame,Format.loan,Format.owner] at * <;>
    census_contains

end Census
end Engine
end Interval.Live
