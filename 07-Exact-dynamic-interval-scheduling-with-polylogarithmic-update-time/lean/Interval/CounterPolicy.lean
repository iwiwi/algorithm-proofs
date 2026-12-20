module

public import Interval.RegisterInput

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

namespace Registers

open Storage (after entry Account Banks Sees Pathway valid)

namespace Counter

/-- Only counters subject to merging are summed. Median ticks count
twice because the compiler may charge both their traversal and the
emission they encode. Shift depth has its own conserved allowance. -/
structure Amount where
  sum : Nat
  shift : Nat

def Amount.add (u v : Amount) : Amount := ⟨u.sum+v.sum,u.shift+v.shift⟩

def request : {a : Port} → Req τ a → Amount
  | _,.first _ _ _ a => ⟨a,0⟩
  | _,.border _ _ _ _ => ⟨0,0⟩
  | _,.meld _ _ _ _ _ => ⟨0,0⟩
  | _,.clip _ _ _ _ _ => ⟨0,0⟩
  | _,.merge _ _ _ _ => ⟨0,0⟩
  | _,.dye _ _ _ _ => ⟨0,0⟩
  | _,.spread _ _ _ _ _ => ⟨0,0⟩
  | _,.mask _ _ _ _ => ⟨0,0⟩
  | _,.fuse _ _ _ _ => ⟨0,0⟩
  | _,.slice _ _ _ _ => ⟨0,0⟩
  | _,.assemble _ _ _ => ⟨0,0⟩
  | _,.point _ _ _ _ => ⟨0,0⟩
  | _,.inverse _ _ _ _ _ _ => ⟨0,0⟩
  | _,.suffix _ _ _ _ _ => ⟨0,0⟩
  | _,.prefixPart _ _ _ _ _ => ⟨0,0⟩
  | _,.span _ _ _ _ _ => ⟨0,0⟩
  | _,.locate _ _ _ _ => ⟨0,0⟩
  | _,.earlier _ _ _ _ _ => ⟨0,0⟩
  | _,.tall _ _ _ => ⟨0,0⟩
  | _,.observe _ _ _ _ => ⟨0,0⟩
  | _,.seek _ _ _ _ => ⟨0,0⟩
  | _,.ask _ _ _ _ _ _ => ⟨0,0⟩
  | _,.probe _ _ _ _ _ => ⟨0,0⟩
  | _,.both _ _ _ _ _ _ => ⟨0,0⟩
  | _,.joinTest _ _ _ _ _ => ⟨0,0⟩
  | _,.changeTest _ _ _ _ _ _ _ => ⟨0,0⟩
  | _,.emit _ _ _ _ _ _ => ⟨0,0⟩
  | _,.send _ _ _ _ _ => ⟨0,0⟩
  | _,.plan _ _ _ => ⟨0,0⟩
  | _,.compile _ _ _ xs => ⟨xs.leaves+xs.time,0⟩
  | _,.repair _ _ _ _ _ _ => ⟨0,0⟩
  | _,.copy _ _ _ _ => ⟨0,0⟩
  | _,.append _ _ => ⟨0,0⟩
  | _,.enumerate _ _ _ => ⟨0,0⟩
  | _,.partition _ _ => ⟨0,0⟩
  | _,.construct _ _ _ _ _ _ => ⟨0,0⟩
  | _,.rejoin _ _ _ _ _ _ _ _ _ size => ⟨size,0⟩
  | _,.revise _ _ _ _ _ _ _ => ⟨0,0⟩
  | _,.move _ _ _ _ _ _ _ => ⟨0,0⟩
  | _,.sweep _ _ _ _ _ => ⟨0,0⟩
  | _,.owns _ _ _ _ => ⟨0,0⟩
  | _,.collect _ _ _ => ⟨0,0⟩
  | _,.reframe _ _ _ _ _ _ => ⟨0,0⟩
  | _,.evacuate _ _ _ _ _ => ⟨0,0⟩
  | _,.pop _ _ _ _ _ _ => ⟨0,0⟩
  | _,.push _ _ _ r _ _ => ⟨r,0⟩
  | _,.carry _ _ _ r _ _ _ => ⟨r,0⟩
  | _,.lookup _ _ _ => ⟨0,0⟩
  | _,.assign s _ _ _ => ⟨nodes s,0⟩
  | _,.tabulate _ _ => ⟨0,0⟩
  | _,.bisect _ _ => ⟨0,0⟩
  | _,.weave _ _ => ⟨0,0⟩
  | _,.sort _ _ => ⟨0,0⟩
  | _,.map _ => ⟨0,0⟩
  | _,.split _ _ => ⟨0,0⟩
  | _,.select _ _ => ⟨0,0⟩
  | _,.flatten _ => ⟨0,0⟩
  | _,.concat _ _ => ⟨0,0⟩
  | _,.inject _ _ => ⟨0,0⟩
  | _,.replace _ _ => ⟨0,0⟩
  | _,.insert _ t => ⟨vertices t,0⟩
  | _,.retire _ _ => ⟨0,0⟩
  | _,.setup _ _ => ⟨0,0⟩
  | _,.route _ t s _ => ⟨vertices t + nodes s,0⟩
  | _,.stage _ _ s _ => ⟨Phys.host s,0⟩
  | _,.build _ _ => ⟨0,0⟩
  | _,.reset _ _ _ => ⟨0,0⟩
  | _,.refresh _ _ => ⟨0,0⟩
  | _,.width _ d => ⟨0,d⟩
  | _,.read _ _ => ⟨0,0⟩
  | _,.init w _ => ⟨0,w.w⟩
  | _,.edit w s _ => ⟨Phys.host s.ctl + s.age+s.seed+s.delta,w.w⟩
  | _,.query _ => ⟨0,0⟩

def frame : {a d : Port} → Frame τ a d → Amount
  | _,_,.boundary _ => ⟨0,0⟩
  | _,_,.balanceL _ _ => ⟨0,0⟩
  | _,_,.balanceR _ _ => ⟨0,0⟩
  | _,_,.increase n => ⟨n,0⟩
  | _,_,.clipJoin _ _ _ => ⟨0,0⟩
  | _,_,.seam _ _ _ _ => ⟨0,0⟩
  | _,_,.cross _ _ _ n => ⟨n,0⟩
  | _,_,.trimmed _ _ n => ⟨n,0⟩
  | _,_,.fill _ _ _ _ => ⟨0,0⟩
  | _,_,.dyed _ _ _ n => ⟨n,0⟩
  | _,_,.coat _ _ _ => ⟨0,0⟩
  | _,_,.coated _ _ n => ⟨n,0⟩
  | _,_,.sampleMask _ _ _ _ => ⟨0,0⟩
  | _,_,.selected _ _ _ _ _ n => ⟨n,0⟩
  | _,_,.fuseFull _ _ _ => ⟨0,0⟩
  | _,_,.fuseMask _ n => ⟨n,0⟩
  | _,_,.sliceFull _ _ _ _ => ⟨0,0⟩
  | _,_,.sliceMask _ _ _ _ n => ⟨n,0⟩
  | _,_,.sliceBase _ _ n => ⟨n,0⟩
  | _,_,.halfL _ _ _ _ => ⟨0,0⟩
  | _,_,.halfR _ _ _ _ n => ⟨n,0⟩
  | _,_,.assembledL _ _ _ n => ⟨n,0⟩
  | _,_,.assembledR _ _ n => ⟨n,0⟩
  | _,_,.united n => ⟨n,0⟩
  | _,_,.suffix _ _ _ _ => ⟨0,0⟩
  | _,_,.pick _ => ⟨0,0⟩
  | _,_,.firstHit _ _ _ => ⟨0,0⟩
  | _,_,.isSome => ⟨0,0⟩
  | _,_,.atPoint _ _ _ => ⟨0,0⟩
  | _,_,.atJob _ => ⟨0,0⟩
  | _,_,.threshold _ _ _ _ => ⟨0,0⟩
  | _,_,.later _ => ⟨0,0⟩
  | _,_,.filter _ => ⟨0,0⟩
  | _,_,.last => ⟨0,0⟩
  | _,_,.probeFirst _ _ _ _ _ => ⟨0,0⟩
  | _,_,.probeSecond _ _ _ _ _ _ => ⟨0,0⟩
  | _,_,.probeHit _ _ _ _ => ⟨0,0⟩
  | _,_,.probeValue => ⟨0,0⟩
  | _,_,.probeL _ _ _ _ => ⟨0,0⟩
  | _,_,.probeR _ _ _ _ _ => ⟨0,0⟩
  | _,_,.both _ _ _ => ⟨0,0⟩
  | _,_,.joinL _ _ _ _ _ => ⟨0,0⟩
  | _,_,.joinR _ _ _ _ _ _ => ⟨0,0⟩
  | _,_,.joinX _ _ _ _ _ _ _ => ⟨0,0⟩
  | _,_,.joinY _ _ _ _ _ _ _ _ => ⟨0,0⟩
  | _,_,.joinHit _ _ _ _ _ _ => ⟨0,0⟩
  | _,_,.splitOn => ⟨0,0⟩
  | _,_,.changeL _ _ _ _ _ _ _ => ⟨0,0⟩
  | _,_,.changeR _ _ _ _ _ _ _ _ => ⟨0,0⟩
  | _,_,.choice _ _ _ _ _ _ => ⟨0,0⟩
  | _,_,.emitR _ _ _ _ _ => ⟨0,0⟩
  | _,_,.emitL r => ⟨r,0⟩
  | _,_,.sendR _ _ _ _ => ⟨0,0⟩
  | _,_,.sendL r d => ⟨r+d,0⟩
  | _,_,.planL _ _ => ⟨0,0⟩
  | _,_,.planR _ _ d => ⟨2*d,0⟩
  | _,_,.planned _ _ _ time => ⟨time,0⟩
  | _,_,.compiled _ time ticks => ⟨time+2*ticks,0⟩
  | _,_,.compile _ _ _ => ⟨0,0⟩
  | _,_,.cons _ => ⟨0,0⟩
  | _,_,.listedL _ _ _ => ⟨0,0⟩
  | _,_,.listedR _ => ⟨0,0⟩
  | _,_,.partition _ _ => ⟨0,0⟩
  | _,_,.divide _ _ _ _ _ _ _ => ⟨0,0⟩
  | _,_,.madeL _ _ _ _ _ _ _ => ⟨0,0⟩
  | _,_,.madeR _ _ _ _ _ d => ⟨d,0⟩
  | _,_,.height _ _ _ _ _ _ _ d => ⟨d,0⟩
  | _,_,.makeNode _ _ _ d => ⟨d,0⟩
  | _,_,.newHeight _ _ _ _ _ _ _ _ _ size => ⟨size,0⟩
  | _,_,.repaired _ _ _ _ size => ⟨size,0⟩
  | _,_,.editL _ _ _ _ _ _ _ => ⟨0,0⟩
  | _,_,.editPoint _ _ _ _ _ _ _ _ d => ⟨d,0⟩
  | _,_,.editR _ _ _ _ _ _ => ⟨0,0⟩
  | _,_,.rebuild _ _ _ _ _ => ⟨0,0⟩
  | _,_,.moveL _ _ _ => ⟨0,0⟩
  | _,_,.moveR _ _ _ => ⟨0,0⟩
  | _,_,.sweepL _ _ _ _ _ _ _ => ⟨0,0⟩
  | _,_,.sweepR _ _ _ _ _ d => ⟨d,0⟩
  | _,_,.collected _ _ _ => ⟨0,0⟩
  | _,_,.reframed _ _ _ _ _ => ⟨0,0⟩
  | _,_,.saved _ _ d => ⟨d,0⟩
  | _,_,.evacuated _ _ _ _ => ⟨0,0⟩
  | _,_,.found _ _ _ _ _ _ _ _ => ⟨0,0⟩
  | _,_,.popped _ _ _ _ _ => ⟨0,0⟩
  | _,_,.updated _ _ d => ⟨d,0⟩
  | _,_,.carryJobs _ _ _ r _ _ _ => ⟨r,0⟩
  | _,_,.carryNext _ _ _ r _ _ => ⟨r,0⟩
  | _,_,.assignL s => ⟨nodes s,0⟩
  | _,_,.assignR s => ⟨nodes s,0⟩
  | _,_,.tabulate _ _ => ⟨0,0⟩
  | _,_,.bisect _ => ⟨0,0⟩
  | _,_,.cut _ => ⟨0,0⟩
  | _,_,.sortL _ _ => ⟨0,0⟩
  | _,_,.sortR _ => ⟨0,0⟩
  | _,_,.map _ => ⟨0,0⟩
  | _,_,.split _ => ⟨0,0⟩
  | _,_,.select _ => ⟨0,0⟩
  | _,_,.selectL _ _ _ => ⟨0,0⟩
  | _,_,.selectR _ l => ⟨vertices l,0⟩
  | _,_,.flatL _ _ => ⟨0,0⟩
  | _,_,.flatR _ _ => ⟨0,0⟩
  | _,_,.inject _ => ⟨0,0⟩
  | _,_,.replaced => ⟨0,0⟩
  | _,_,.inserted => ⟨0,0⟩
  | _,_,.insertL _ r => ⟨vertices r,0⟩
  | _,_,.insertR _ l => ⟨vertices l,0⟩
  | _,_,.retire _ => ⟨0,0⟩
  | _,_,.sorted _ _ => ⟨0,0⟩
  | _,_,.keys _ _ => ⟨0,0⟩
  | _,_,.spatial _ _ => ⟨0,0⟩
  | _,_,.dictionary _ => ⟨0,0⟩
  | _,_,.insertedAt _ _ s _ => ⟨nodes s,0⟩
  | _,_,.retired _ s _ _ _ => ⟨nodes s,0⟩
  | _,_,.assigned _ _ => ⟨0,0⟩
  | _,_,.routed _ _ _ _ => ⟨0,0⟩
  | _,_,.located _ _ c => ⟨nodes c.slots,0⟩
  | _,_,.removed _ _ _ _ _ => ⟨0,0⟩
  | _,_,.ready _ _ _ _ _ => ⟨0,0⟩
  | _,_,.final _ _ d => ⟨d,0⟩
  | _,_,.setup _ _ => ⟨0,0⟩
  | _,_,.opened _ _ _ => ⟨0,0⟩
  | _,_,.reset _ => ⟨0,0⟩
  | _,_,.refresh _ _ => ⟨0,0⟩
  | _,_,.width => ⟨0,1⟩
  | _,_,.report => ⟨0,0⟩
  | _,_,.started _ _ => ⟨0,0⟩
  | _,_,.staged _ s _ => ⟨Phys.host s.ctl + s.age+s.seed+s.delta,0⟩
  | _,_,.start => ⟨0,0⟩
  | _,_,.settle _ age seed delta => ⟨age+seed+delta,0⟩
  | _,_,.install age _ _ _ => ⟨age,0⟩
  | _,_,.finish _ _ age seed delta _ _ _ => ⟨age+seed+delta,0⟩

def result : (a : Port) → Payload τ a → Amount
  | .first,v => ⟨v.2,0⟩
  | .border,v => ⟨v.2,0⟩
  | .rope,v => ⟨v.bill,0⟩
  | .panel,v => ⟨v.bill,0⟩
  | .source,v => ⟨v.bill,0⟩
  | .tag,_ => ⟨0,0⟩
  | .key,_ => ⟨0,0⟩
  | .maybe,_ => ⟨0,0⟩
  | .flag,_ => ⟨0,0⟩
  | .value,_ => ⟨0,0⟩
  | .choice,_ => ⟨0,0⟩
  | .batch,v => ⟨v.leaves + v.time,0⟩
  | .median,v => ⟨2*v.ticks,0⟩
  | .table,v => ⟨v.value.heap,0⟩
  | .jobs,_ => ⟨0,0⟩
  | .halves,_ => ⟨0,0⟩
  | .region,v => ⟨v.value.heap,0⟩
  | .revision,v => ⟨v.value.heap,0⟩
  | .stack,v => ⟨v.value.heap,0⟩
  | .item,_ => ⟨0,0⟩
  | .slots,v => ⟨nodes v,0⟩
  | .tokens,_ => ⟨0,0⟩
  | .split,_ => ⟨0,0⟩
  | .tree,v => ⟨vertices v,0⟩
  | .path,_ => ⟨0,0⟩
  | .moved,v => ⟨vertices v.1,0⟩
  | .routed,_ => ⟨0,0⟩
  | .setup,_ => ⟨0,0⟩
  | .operation,v => ⟨v.value.heap,0⟩
  | .depth,v => ⟨0,v⟩
  | .finished,v => ⟨v.state.age + v.state.seed + v.state.delta,0⟩
  | .number,_ => ⟨0,0⟩

variable {a d : Port}

def command : Instr τ a → Amount
  | .ret v => result a v
  | .go q => request q
  | .push q k => (request q).add (frame k)

def stack : {a : Port} → Stack τ .finished a → Amount
  | _,.empty => ⟨0,0⟩
  | _,.more k s => (frame k).add (stack s)

def total : Config τ .finished → Amount
  | .live x s => (command x).add (stack s)
  | .halt v => result .finished v

structure Change (left right : Amount) : Prop where
  sum : right.sum ≤ left.sum + 2
  bits : right.shift ≤ left.shift

def Start (q : Req τ a) := Change (request q) (command (dispatch q))
def Finish (k : Frame τ a d) (v : Payload τ a) :=
  Change ((result a v).add (frame k)) (command (resume k v))

attribute [local simp] request frame result

end Counter
end Registers
end Engine
end Interval.Live
