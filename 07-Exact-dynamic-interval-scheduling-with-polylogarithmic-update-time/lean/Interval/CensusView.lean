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

def middle (retired : Bool) (s : Slots τ) : Role τ :=
  if retired then .own s else .echo s

/-- Classify all host pointers of the controller, including borrowed roots. -/
def request : {a : Port} → Req τ a → View τ
  | _,.first _ _ _ _ => blank τ
  | _,.border _ _ _ _ => blank τ
  | _,.meld _ _ _ _ _ => blank τ
  | _,.clip _ _ _ _ _ => blank τ
  | _,.merge _ _ _ _ => blank τ
  | _,.dye _ _ _ _ => blank τ
  | _,.spread _ _ _ _ _ => blank τ
  | _,.mask _ _ _ _ => blank τ
  | _,.fuse _ _ _ _ => blank τ
  | _,.slice _ _ _ _ => blank τ
  | _,.assemble _ _ _ => blank τ
  | _,.point _ _ _ _ => blank τ
  | _,.inverse _ _ _ _ _ _ => blank τ
  | _,.suffix _ _ _ _ _ => blank τ
  | _,.prefixPart _ _ _ _ _ => blank τ
  | _,.span _ _ _ _ _ => blank τ
  | _,.locate _ _ _ _ => blank τ
  | _,.earlier _ _ _ _ _ => blank τ
  | _,.tall _ _ _ => blank τ
  | _,.observe _ _ _ _ => blank τ
  | _,.seek _ _ _ _ => blank τ
  | _,.ask _ _ _ _ _ _ => blank τ
  | _,.probe _ _ _ _ _ => blank τ
  | _,.both _ _ _ _ _ _ => blank τ
  | _,.joinTest _ _ _ _ _ => blank τ
  | _,.changeTest _ _ _ _ _ _ _ => blank τ
  | _,.emit _ _ _ _ _ _ => blank τ
  | _,.send _ _ _ _ _ => blank τ
  | _,.plan _ _ _ => blank τ
  | _,.compile _ _ _ _ => blank τ
  | _,.repair _ _ _ _ _ _ => blank τ
  | _,.copy _ _ _ _ => blank τ
  | _,.append _ _ => blank τ
  | _,.enumerate _ _ _ => blank τ
  | _,.partition _ _ => blank τ
  | _,.construct _ _ t _ _ _ => ⟨[t],[]⟩
  | _,.rejoin _ _ _ _ _ _ _ _ _ _ => blank τ
  | _,.revise _ _ _ t _ _ _ => ⟨[t],[]⟩
  | _,.move _ _ _ t _ _ _ => ⟨[t],[]⟩
  | _,.sweep _ t _ _ _ => ⟨[t],[]⟩
  | _,.owns _ _ t _ => ⟨[t],[]⟩
  | _,.collect _ _ _ => blank τ
  | _,.reframe _ _ t _ _ _ => ⟨[t],[]⟩
  | _,.evacuate t _ _ _ _ => ⟨[t],[]⟩
  | _,.pop _ t _ _ _ _ => ⟨[t],[]⟩
  | _,.push _ t _ _ _ _ => ⟨[t],[]⟩
  | _,.carry _ t _ _ _ _ _ => ⟨[t],[]⟩
  | _,.lookup s _ _ => ⟨[],[.cursor s]⟩
  | _,.assign s _ _ _ => ⟨[],[.own s]⟩
  | _,.tabulate _ _ => blank τ
  | _,.bisect _ _ => blank τ
  | _,.weave _ _ => blank τ
  | _,.sort _ _ => blank τ
  | _,.map _ => blank τ
  | _,.split _ _ => blank τ
  | _,.select _ _ => blank τ
  | _,.flatten t => ⟨[t],[]⟩
  | _,.concat _ _ => blank τ
  | _,.inject _ _ => blank τ
  | _,.replace t _ => ⟨[t],[]⟩
  | _,.insert _ t => ⟨[t],[]⟩
  | _,.retire t _ => ⟨[t],[]⟩
  | _,.setup _ _ => blank τ
  | _,.route _ t s _ => ⟨[t],[.own s]⟩
  | _,.stage _ _ s _ => ⟨[s.tree],[.own s.slots]⟩
  | _,.build _ _ => blank τ
  | _,.reset _ _ u => ⟨[u.tree],[.cursor u.slots]⟩
  | _,.refresh _ u => ⟨[u.tree],[.shared u.slots]⟩
  | _,.width _ _ => blank τ
  | _,.read _ _ => blank τ
  | _,.init _ _ => blank τ
  | _,.edit _ s _ => ⟨[s.ctl.tree],[.own s.ctl.slots]⟩
  | _,.query s => ⟨[s.ctl.tree],[.own s.ctl.slots]⟩

def frame : {a d : Port} → Frame τ a d → View τ
  | _,_,.boundary _ => blank τ
  | _,_,.balanceL _ _ => blank τ
  | _,_,.balanceR _ _ => blank τ
  | _,_,.increase _ => blank τ
  | _,_,.clipJoin _ _ _ => blank τ
  | _,_,.seam _ _ _ _ => blank τ
  | _,_,.cross _ _ _ _ => blank τ
  | _,_,.trimmed _ _ _ => blank τ
  | _,_,.fill _ _ _ _ => blank τ
  | _,_,.dyed _ _ _ _ => blank τ
  | _,_,.coat _ _ _ => blank τ
  | _,_,.coated _ _ _ => blank τ
  | _,_,.sampleMask _ _ _ _ => blank τ
  | _,_,.selected _ _ _ _ _ _ => blank τ
  | _,_,.fuseFull _ _ _ => blank τ
  | _,_,.fuseMask _ _ => blank τ
  | _,_,.sliceFull _ _ _ _ => blank τ
  | _,_,.sliceMask _ _ _ _ _ => blank τ
  | _,_,.sliceBase _ _ _ => blank τ
  | _,_,.halfL _ _ _ _ => blank τ
  | _,_,.halfR _ _ _ _ _ => blank τ
  | _,_,.assembledL _ _ _ _ => blank τ
  | _,_,.assembledR _ _ _ => blank τ
  | _,_,.united _ => blank τ
  | _,_,.suffix _ _ _ _ => blank τ
  | _,_,.pick _ => blank τ
  | _,_,.firstHit _ _ _ => blank τ
  | _,_,.isSome => blank τ
  | _,_,.atPoint _ _ _ => blank τ
  | _,_,.atJob _ => blank τ
  | _,_,.threshold _ _ _ _ => blank τ
  | _,_,.later _ => blank τ
  | _,_,.filter _ => blank τ
  | _,_,.last => blank τ
  | _,_,.probeFirst _ _ _ _ _ => blank τ
  | _,_,.probeSecond _ _ _ _ _ _ => blank τ
  | _,_,.probeHit _ _ _ _ => blank τ
  | _,_,.probeValue => blank τ
  | _,_,.probeL _ _ _ _ => blank τ
  | _,_,.probeR _ _ _ _ _ => blank τ
  | _,_,.both _ _ _ => blank τ
  | _,_,.joinL _ _ _ _ _ => blank τ
  | _,_,.joinR _ _ _ _ _ _ => blank τ
  | _,_,.joinX _ _ _ _ _ _ _ => blank τ
  | _,_,.joinY _ _ _ _ _ _ _ _ => blank τ
  | _,_,.joinHit _ _ _ _ _ _ => blank τ
  | _,_,.splitOn => blank τ
  | _,_,.changeL _ _ _ _ _ _ _ => blank τ
  | _,_,.changeR _ _ _ _ _ _ _ _ => blank τ
  | _,_,.choice _ _ _ _ _ _ => blank τ
  | _,_,.emitR _ _ _ _ _ => blank τ
  | _,_,.emitL _ => blank τ
  | _,_,.sendR _ _ _ _ => blank τ
  | _,_,.sendL _ _ => blank τ
  | _,_,.planL _ _ => blank τ
  | _,_,.planR _ _ _ => blank τ
  | _,_,.planned _ _ _ _ => blank τ
  | _,_,.compiled _ _ _ => blank τ
  | _,_,.compile _ _ _ => blank τ
  | _,_,.cons _ => blank τ
  | _,_,.listedL _ _ _ => blank τ
  | _,_,.listedR _ => blank τ
  | _,_,.partition _ _ => blank τ
  | _,_,.divide _ _ _ l r _ _ => ⟨[l,r],[]⟩
  | _,_,.madeL _ _ _ r _ _ _ => ⟨[r],[]⟩
  | _,_,.madeR _ _ _ _ _ _ => blank τ
  | _,_,.height _ _ _ _ _ _ _ _ => blank τ
  | _,_,.makeNode _ _ _ _ => blank τ
  | _,_,.newHeight _ _ _ _ _ _ _ _ _ _ => blank τ
  | _,_,.repaired _ _ _ _ _ => blank τ
  | _,_,.editL _ _ _ _ _ _ _ => blank τ
  | _,_,.editPoint _ _ _ _ _ _ _ _ _ => blank τ
  | _,_,.editR _ _ _ _ _ _ => blank τ
  | _,_,.rebuild _ _ t _ _ => ⟨[t],[]⟩
  | _,_,.moveL _ _ _ => blank τ
  | _,_,.moveR _ _ _ => blank τ
  | _,_,.sweepL _ _ r _ _ _ _ => ⟨[r],[]⟩
  | _,_,.sweepR _ _ _ _ _ _ => blank τ
  | _,_,.collected _ _ _ => blank τ
  | _,_,.reframed _ _ t _ _ => ⟨[t],[]⟩
  | _,_,.saved _ _ _ => blank τ
  | _,_,.evacuated _ t _ _ => ⟨[t],[]⟩
  | _,_,.found _ t _ _ _ _ _ _ => ⟨[t],[]⟩
  | _,_,.popped _ t _ _ _ => ⟨[t],[]⟩
  | _,_,.updated _ _ _ => blank τ
  | _,_,.carryJobs _ t _ _ _ _ _ => ⟨[t],[]⟩
  | _,_,.carryNext _ t _ _ _ _ => ⟨[t],[]⟩
  | _,_,.assignL s => ⟨[],[.parent s]⟩
  | _,_,.assignR s => ⟨[],[.parent s]⟩
  | _,_,.tabulate _ _ => blank τ
  | _,_,.bisect _ => blank τ
  | _,_,.cut _ => blank τ
  | _,_,.sortL _ _ => blank τ
  | _,_,.sortR _ => blank τ
  | _,_,.map _ => blank τ
  | _,_,.split _ => blank τ
  | _,_,.select _ => blank τ
  | _,_,.selectL _ _ _ => blank τ
  | _,_,.selectR _ l => ⟨[l],[]⟩
  | _,_,.flatL _ r => ⟨[r],[]⟩
  | _,_,.flatR _ _ => blank τ
  | _,_,.inject _ => blank τ
  | _,_,.replaced => blank τ
  | _,_,.inserted => blank τ
  | _,_,.insertL _ r => ⟨[r],[]⟩
  | _,_,.insertR _ l => ⟨[l],[]⟩
  | _,_,.retire r => ⟨[r],[]⟩
  | _,_,.sorted _ _ => blank τ
  | _,_,.keys _ _ => blank τ
  | _,_,.spatial _ _ => blank τ
  | _,_,.dictionary t => ⟨[t],[]⟩
  | _,_,.insertedAt _ t s _ => ⟨[t],[.own s]⟩
  | _,_,.retired _ s _ t _ => ⟨[t],[.own s]⟩
  | _,_,.assigned t _ => ⟨[t],[]⟩
  | _,_,.routed _ _ _ _ => blank τ
  | _,_,.located _ _ c => ⟨[c.tree],[.own c.slots]⟩
  | _,_,.removed _ t _ _ _ => ⟨[t],[]⟩
  | _,_,.ready _ t s _ _ => ⟨[t],[.own s]⟩
  | _,_,.final t s _ => ⟨[t],[.own s]⟩
  | _,_,.setup _ _ => blank τ
  | _,_,.opened t s _ => ⟨[t],[.own s]⟩
  | _,_,.reset _ => blank τ
  | _,_,.refresh t s => ⟨[t],[.shared s]⟩
  | _,_,.width => blank τ
  | _,_,.report => blank τ
  | _,_,.started _ _ => blank τ
  | _,_,.staged _ s _ => ⟨[s.ctl.tree],[.own s.ctl.slots]⟩
  | _,_,.start => ⟨[],[.stop]⟩
  | _,_,.settle _ _ _ _ => ⟨[],[.stop]⟩
  | _,_,.install _ _ mid retired => ⟨[mid.tree],[middle retired mid.slots]⟩
  | _,_,.finish _ c _ _ _ _ mid retired => ⟨[c.tree,mid.tree],[.shared c.slots,middle retired mid.slots]⟩

def result : (a : Port) → Payload τ a → View τ
  | .first,_ => blank τ
  | .border,_ => blank τ
  | .rope,_ => blank τ
  | .panel,_ => blank τ
  | .source,_ => blank τ
  | .tag,_ => blank τ
  | .key,_ => blank τ
  | .maybe,_ => blank τ
  | .flag,_ => blank τ
  | .value,_ => blank τ
  | .choice,_ => blank τ
  | .batch,_ => blank τ
  | .median,_ => blank τ
  | .table,_ => blank τ
  | .jobs,_ => blank τ
  | .halves,_ => blank τ
  | .region,_ => blank τ
  | .revision,_ => blank τ
  | .stack,_ => blank τ
  | .item,_ => blank τ
  | .slots,v => ⟨[],[.own v]⟩
  | .tokens,_ => blank τ
  | .split,_ => blank τ
  | .tree,v => ⟨[v],[]⟩
  | .path,_ => blank τ
  | .moved,v => ⟨[v.1],[]⟩
  | .routed,v => ⟨[v.1],[.own v.2.2]⟩
  | .setup,v => ⟨[v.1],[.own v.2]⟩
  | .operation,v => ⟨[v.value.out.tree],[.shared v.value.out.slots]⟩
  | .depth,_ => blank τ
  | .finished,v => ⟨[v.state.ctl.tree,v.middle.tree],[.shared v.state.ctl.slots,middle v.retireHost v.middle.slots]⟩
  | .number,_ => blank τ

variable {a d : Port}

def head : Instr τ a → View τ
  | .ret v => result a v
  | .go q => request q
  | .push q k => (request q).plus (frame k)

def stack : {a : Port} → Stack τ d a → View τ
  | _,.empty => blank τ
  | _,.more k s => (frame k).plus (stack s)

def atStep : Config τ d → View τ
  | .live i s => (head i).plus (stack s)
  | .halt v => result d v

attribute [local simp] request frame result

end Census
end Engine
end Interval.Live
