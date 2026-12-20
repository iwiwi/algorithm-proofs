module

public import Interval.HostPaths

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

namespace Host

/-- Live host records and the remaining allowance to retire old
spatial records. Slot assignments reuse a node or open a missing one.
A deferred assignment frame owns the parent and its other child. -/
structure Load where
  live : Nat
  due : Nat

def noneDue : Load := ⟨0,0⟩
def Load.add (l r : Load) : Load := ⟨l.live+r.live,l.due+r.due⟩

def request : {a : Port} → Req τ a → Load
  | _,.first _ _ _ _ => noneDue
  | _,.border _ _ _ _ => noneDue
  | _,.meld _ _ _ _ _ => noneDue
  | _,.clip _ _ _ _ _ => noneDue
  | _,.merge _ _ _ _ => noneDue
  | _,.dye _ _ _ _ => noneDue
  | _,.spread _ _ _ _ _ => noneDue
  | _,.mask _ _ _ _ => noneDue
  | _,.fuse _ _ _ _ => noneDue
  | _,.slice _ _ _ _ => noneDue
  | _,.assemble _ _ _ => noneDue
  | _,.point _ _ _ _ => noneDue
  | _,.inverse _ _ _ _ _ _ => noneDue
  | _,.suffix _ _ _ _ _ => noneDue
  | _,.prefixPart _ _ _ _ _ => noneDue
  | _,.span _ _ _ _ _ => noneDue
  | _,.locate _ _ _ _ => noneDue
  | _,.earlier _ _ _ _ _ => noneDue
  | _,.tall _ _ _ => noneDue
  | _,.observe _ _ _ _ => noneDue
  | _,.seek _ _ _ _ => noneDue
  | _,.ask _ _ _ _ _ _ => noneDue
  | _,.probe _ _ _ _ _ => noneDue
  | _,.both _ _ _ _ _ _ => noneDue
  | _,.joinTest _ _ _ _ _ => noneDue
  | _,.changeTest _ _ _ _ _ _ _ => noneDue
  | _,.emit _ _ _ _ _ _ => noneDue
  | _,.send _ _ _ _ _ => noneDue
  | _,.plan _ _ _ => noneDue
  | _,.compile _ _ _ _ => noneDue
  | _,.repair _ _ _ _ _ _ => noneDue
  | _,.copy _ _ _ _ => noneDue
  | _,.append _ _ => noneDue
  | _,.enumerate _ _ _ => noneDue
  | _,.partition _ _ => noneDue
  | _,.construct _ _ _ _ _ _ => noneDue
  | _,.rejoin _ _ _ _ _ _ _ _ _ _ => noneDue
  | _,.revise _ _ _ _ _ _ _ => noneDue
  | _,.move _ _ _ _ _ _ _ => noneDue
  | _,.sweep _ _ _ _ _ => noneDue
  | _,.owns _ _ _ _ => noneDue
  | _,.collect _ _ _ => noneDue
  | _,.reframe _ _ _ _ _ _ => noneDue
  | _,.evacuate _ _ _ _ _ => noneDue
  | _,.pop _ _ _ _ _ _ => noneDue
  | _,.push _ _ _ _ _ _ => noneDue
  | _,.carry _ _ _ _ _ _ _ => noneDue
  | _,.lookup _ _ _ => noneDue
  | _,.assign s _ _ _ => ⟨nodes s,0⟩
  | _,.tabulate _ _ => noneDue
  | _,.bisect _ _ => noneDue
  | _,.weave _ _ => noneDue
  | _,.sort _ _ => noneDue
  | _,.map _ => noneDue
  | _,.split _ _ => noneDue
  | _,.select _ _ => noneDue
  | _,.flatten _ => noneDue
  | _,.concat _ _ => noneDue
  | _,.inject _ _ => noneDue
  | _,.replace _ _ => noneDue
  | _,.insert _ _ => noneDue
  | _,.retire t path => ⟨cut t path,cut t path⟩
  | _,.setup _ _ => noneDue
  | _,.route _ t s _ => ⟨vertices t + nodes s,vertices t⟩
  | _,.stage _ _ s _ => ⟨Phys.host s,vertices s.tree⟩
  | _,.build _ _ => noneDue
  | _,.reset _ _ _ => noneDue
  | _,.refresh _ u => ⟨Phys.host u,0⟩
  | _,.width _ _ => noneDue
  | _,.read _ _ => noneDue
  | _,.init _ _ => noneDue
  | _,.edit _ s _ => ⟨Phys.host s.ctl,vertices s.ctl.tree⟩
  | _,.query _ => noneDue

def frame : {a d : Port} → Frame τ a d → Load
  | _,_,.boundary _ => noneDue
  | _,_,.balanceL _ _ => noneDue
  | _,_,.balanceR _ _ => noneDue
  | _,_,.increase _ => noneDue
  | _,_,.clipJoin _ _ _ => noneDue
  | _,_,.seam _ _ _ _ => noneDue
  | _,_,.cross _ _ _ _ => noneDue
  | _,_,.trimmed _ _ _ => noneDue
  | _,_,.fill _ _ _ _ => noneDue
  | _,_,.dyed _ _ _ _ => noneDue
  | _,_,.coat _ _ _ => noneDue
  | _,_,.coated _ _ _ => noneDue
  | _,_,.sampleMask _ _ _ _ => noneDue
  | _,_,.selected _ _ _ _ _ _ => noneDue
  | _,_,.fuseFull _ _ _ => noneDue
  | _,_,.fuseMask _ _ => noneDue
  | _,_,.sliceFull _ _ _ _ => noneDue
  | _,_,.sliceMask _ _ _ _ _ => noneDue
  | _,_,.sliceBase _ _ _ => noneDue
  | _,_,.halfL _ _ _ _ => noneDue
  | _,_,.halfR _ _ _ _ _ => noneDue
  | _,_,.assembledL _ _ _ _ => noneDue
  | _,_,.assembledR _ _ _ => noneDue
  | _,_,.united _ => noneDue
  | _,_,.suffix _ _ _ _ => noneDue
  | _,_,.pick _ => noneDue
  | _,_,.firstHit _ _ _ => noneDue
  | _,_,.isSome => noneDue
  | _,_,.atPoint _ _ _ => noneDue
  | _,_,.atJob _ => noneDue
  | _,_,.threshold _ _ _ _ => noneDue
  | _,_,.later _ => noneDue
  | _,_,.filter _ => noneDue
  | _,_,.last => noneDue
  | _,_,.probeFirst _ _ _ _ _ => noneDue
  | _,_,.probeSecond _ _ _ _ _ _ => noneDue
  | _,_,.probeHit _ _ _ _ => noneDue
  | _,_,.probeValue => noneDue
  | _,_,.probeL _ _ _ _ => noneDue
  | _,_,.probeR _ _ _ _ _ => noneDue
  | _,_,.both _ _ _ => noneDue
  | _,_,.joinL _ _ _ _ _ => noneDue
  | _,_,.joinR _ _ _ _ _ _ => noneDue
  | _,_,.joinX _ _ _ _ _ _ _ => noneDue
  | _,_,.joinY _ _ _ _ _ _ _ _ => noneDue
  | _,_,.joinHit _ _ _ _ _ _ => noneDue
  | _,_,.splitOn => noneDue
  | _,_,.changeL _ _ _ _ _ _ _ => noneDue
  | _,_,.changeR _ _ _ _ _ _ _ _ => noneDue
  | _,_,.choice _ _ _ _ _ _ => noneDue
  | _,_,.emitR _ _ _ _ _ => noneDue
  | _,_,.emitL _ => noneDue
  | _,_,.sendR _ _ _ _ => noneDue
  | _,_,.sendL _ _ => noneDue
  | _,_,.planL _ _ => noneDue
  | _,_,.planR _ _ _ => noneDue
  | _,_,.planned _ _ _ _ => noneDue
  | _,_,.compiled _ _ _ => noneDue
  | _,_,.compile _ _ _ => noneDue
  | _,_,.cons _ => noneDue
  | _,_,.listedL _ _ _ => noneDue
  | _,_,.listedR _ => noneDue
  | _,_,.partition _ _ => noneDue
  | _,_,.divide _ _ _ _ _ _ _ => noneDue
  | _,_,.madeL _ _ _ _ _ _ _ => noneDue
  | _,_,.madeR _ _ _ _ _ _ => noneDue
  | _,_,.height _ _ _ _ _ _ _ _ => noneDue
  | _,_,.makeNode _ _ _ _ => noneDue
  | _,_,.newHeight _ _ _ _ _ _ _ _ _ _ => noneDue
  | _,_,.repaired _ _ _ _ _ => noneDue
  | _,_,.editL _ _ _ _ _ _ _ => noneDue
  | _,_,.editPoint _ _ _ _ _ _ _ _ _ => noneDue
  | _,_,.editR _ _ _ _ _ _ => noneDue
  | _,_,.rebuild _ _ _ _ _ => noneDue
  | _,_,.moveL _ _ _ => noneDue
  | _,_,.moveR _ _ _ => noneDue
  | _,_,.sweepL _ _ _ _ _ _ _ => noneDue
  | _,_,.sweepR _ _ _ _ _ _ => noneDue
  | _,_,.collected _ _ _ => noneDue
  | _,_,.reframed _ _ _ _ _ => noneDue
  | _,_,.saved _ _ _ => noneDue
  | _,_,.evacuated _ _ _ _ => noneDue
  | _,_,.found _ _ _ _ _ _ _ _ => noneDue
  | _,_,.popped _ _ _ _ _ => noneDue
  | _,_,.updated _ _ _ => noneDue
  | _,_,.carryJobs _ _ _ _ _ _ _ => noneDue
  | _,_,.carryNext _ _ _ _ _ _ => noneDue
  | _,_,.assignL s => ⟨1+nodes s,0⟩
  | _,_,.assignR s => ⟨1+nodes s,0⟩
  | _,_,.tabulate _ _ => noneDue
  | _,_,.bisect _ => noneDue
  | _,_,.cut _ => noneDue
  | _,_,.sortL _ _ => noneDue
  | _,_,.sortR _ => noneDue
  | _,_,.map _ => noneDue
  | _,_,.split _ => noneDue
  | _,_,.select _ => noneDue
  | _,_,.selectL _ _ _ => noneDue
  | _,_,.selectR _ l => ⟨vertices l,0⟩
  | _,_,.flatL _ _ => noneDue
  | _,_,.flatR _ _ => noneDue
  | _,_,.inject _ => noneDue
  | _,_,.replaced => noneDue
  | _,_,.inserted => noneDue
  | _,_,.insertL _ _ => noneDue
  | _,_,.insertR _ _ => noneDue
  | _,_,.retire r => ⟨vertices r,vertices r⟩
  | _,_,.sorted _ _ => noneDue
  | _,_,.keys _ _ => noneDue
  | _,_,.spatial _ _ => noneDue
  | _,_,.dictionary t => ⟨vertices t,0⟩
  | _,_,.insertedAt _ t s _ => ⟨vertices t+nodes s,vertices t⟩
  | _,_,.retired _ s _ t _ => ⟨vertices t+nodes s,0⟩
  | _,_,.assigned t _ => ⟨vertices t,0⟩
  | _,_,.routed _ _ _ _ => noneDue
  | _,_,.located _ _ c => ⟨Phys.host c,0⟩
  | _,_,.removed _ t _ _ _ => ⟨vertices t,0⟩
  | _,_,.ready _ t s _ _ => ⟨vertices t+nodes s,0⟩
  | _,_,.final t s _ => ⟨vertices t+nodes s,0⟩
  | _,_,.setup _ _ => noneDue
  | _,_,.opened t s _ => ⟨vertices t+nodes s,0⟩
  | _,_,.reset _ => noneDue
  | _,_,.refresh t s => ⟨vertices t+nodes s,0⟩
  | _,_,.width => noneDue
  | _,_,.report => noneDue
  | _,_,.started _ _ => noneDue
  | _,_,.staged _ s _ => ⟨Phys.host s.ctl,vertices s.ctl.tree⟩
  | _,_,.start => noneDue
  | _,_,.settle _ _ _ _ => noneDue
  | _,_,.install _ _ mid retired => ⟨if retired then Phys.host mid else 0,0⟩
  | _,_,.finish _ c _ _ _ _ mid retired => ⟨Phys.host c+(if retired then Phys.host mid else 0),0⟩

/-- A moved tree owns its new path and entire new subtree. Its
unchanged siblings belong to the prior tree until retirement. -/
def result : (a : Port) → Payload τ a → Load
  | .first,_ => noneDue
  | .border,_ => noneDue
  | .rope,_ => noneDue
  | .panel,_ => noneDue
  | .source,_ => noneDue
  | .tag,_ => noneDue
  | .key,_ => noneDue
  | .maybe,_ => noneDue
  | .flag,_ => noneDue
  | .value,_ => noneDue
  | .choice,_ => noneDue
  | .batch,_ => noneDue
  | .median,_ => noneDue
  | .table,_ => noneDue
  | .jobs,_ => noneDue
  | .halves,_ => noneDue
  | .region,_ => noneDue
  | .revision,_ => noneDue
  | .stack,_ => noneDue
  | .item,_ => noneDue
  | .slots,v => ⟨nodes v,0⟩
  | .tokens,_ => noneDue
  | .split,_ => noneDue
  | .tree,v => ⟨vertices v,0⟩
  | .path,_ => noneDue
  | .moved,v => ⟨cut v.1 v.2,0⟩
  | .routed,v => ⟨vertices v.1+nodes v.2.2,0⟩
  | .setup,v => ⟨vertices v.1+nodes v.2,0⟩
  | .operation,v => ⟨Phys.host v.value.out,0⟩
  | .depth,_ => noneDue
  | .finished,v => ⟨Phys.host v.state.ctl+retired v,0⟩
  | .number,_ => noneDue

variable {a d : Port}

def command : Instr τ a → Load
  | .ret v => result a v
  | .go q => request q
  | .push q k => (request q).add (frame k)

def stack : {a : Port} → Stack τ .finished a → Load
  | _,.empty => noneDue
  | _,.more k s => (frame k).add (stack s)

def total : Config τ .finished → Load
  | .live x s => (command x).add (stack s)
  | .halt v => result .finished v

attribute [local simp] request frame result


end Host
end Engine
end Interval.Live
