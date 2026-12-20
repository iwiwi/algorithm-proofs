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

/-- Every captured array is either the unique mutable view, or a
read-only prefix of a bank that remains present. -/
def reqOK (σ : Banks τ) : {a : Port} → Req τ a → Prop
  | _,.first h _ _ _ => Sees σ h
  | _,.border h _ _ _ => Sees σ h
  | _,.meld h _ _ _ _ => h = σ.live
  | _,.clip h _ _ _ _ => h = σ.live
  | _,.merge h _ _ _ => h = σ.live
  | _,.dye h _ _ _ => h = σ.live
  | _,.spread h _ _ _ _ => h = σ.live
  | _,.mask h _ _ _ => h = σ.live
  | _,.fuse h _ _ _ => h = σ.live
  | _,.slice h _ _ _ => h = σ.live
  | _,.assemble h _ _ => h = σ.live
  | _,.point h _ _ _ => Sees σ h
  | _,.inverse h _ _ _ _ _ => Sees σ h
  | _,.suffix h _ _ _ _ => Sees σ h
  | _,.prefixPart h _ _ _ _ => Sees σ h
  | _,.span h _ _ _ _ => Sees σ h
  | _,.locate h _ _ _ => Sees σ h
  | _,.earlier h _ _ _ _ => Sees σ h
  | _,.tall h _ _ => Sees σ h
  | _,.observe h _ _ _ => Sees σ h
  | _,.seek h _ _ _ => Sees σ h
  | _,.ask h _ _ _ _ _ => Sees σ h
  | _,.probe h _ _ _ _ => Sees σ h
  | _,.both h _ _ _ _ _ => Sees σ h
  | _,.joinTest h _ _ _ _ => Sees σ h
  | _,.changeTest h _ _ _ _ _ _ => Sees σ h
  | _,.emit h _ _ _ _ _ => Sees σ h
  | _,.send h _ _ _ _ => Sees σ h
  | _,.plan _ _ _ => True
  | _,.compile h _ _ _ => h = σ.live
  | _,.repair h _ _ _ _ _ => h = σ.live
  | _,.copy g h _ _ => Sees σ g ∧ h = σ.live
  | _,.append _ _ => True
  | _,.enumerate h _ _ => Sees σ h
  | _,.partition _ _ => True
  | _,.construct _ _ _ h _ _ => h = σ.live
  | _,.rejoin _ _ _ h _ _ _ _ _ _ => h = σ.live
  | _,.revise _ _ _ _ h _ _ => h = σ.live
  | _,.move _ _ _ _ h _ _ => h = σ.live
  | _,.sweep g _ h _ _ => Sees σ g ∧ h = σ.live
  | _,.owns h _ _ _ => Sees σ h
  | _,.collect h _ _ => Sees σ h
  | _,.reframe _ _ _ h _ _ => h = σ.live
  | _,.evacuate _ g h _ _ => Sees σ g ∧ h = σ.live
  | _,.pop _ _ _ h _ _ => h = σ.live
  | _,.push _ _ h _ _ _ => h = σ.live
  | _,.carry _ _ h _ _ _ _ => h = σ.live
  | _,.lookup _ _ _ => True
  | _,.assign _ _ _ _ => True
  | _,.tabulate _ _ => True
  | _,.bisect _ _ => True
  | _,.weave _ _ => True
  | _,.sort _ _ => True
  | _,.map _ => True
  | _,.split _ _ => True
  | _,.select _ _ => True
  | _,.flatten _ => True
  | _,.concat _ _ => True
  | _,.inject _ _ => True
  | _,.replace _ _ => True
  | _,.insert _ _ => True
  | _,.retire _ _ => True
  | _,.setup _ _ => True
  | _,.route _ _ _ _ => True
  | _,.stage _ h _ _ => h = σ.live
  | _,.build _ _ => σ.live = []
  | _,.reset _ g _ => Sees σ g ∧ σ.live = []
  | _,.refresh g _ => Sees σ g ∧ σ.live = []
  | _,.width _ _ => True
  | _,.read h _ => Sees σ h
  | _,.init _ _ => σ.live = [] ∧ σ.cold = []
  | _,.edit _ s _ => s.mem = σ.live ∧ σ.cold = []
  | _,.query s => Sees σ s.mem

def frameOK (σ : Banks τ) : {a d : Port} → Frame τ a d → Prop
  | _,_,.boundary _ => True
  | _,_,.balanceL _ _ => True
  | _,_,.balanceR _ _ => True
  | _,_,.increase _ => True
  | _,_,.clipJoin _ _ _ => True
  | _,_,.seam h _ _ _ => h = σ.live
  | _,_,.cross h _ _ _ => h = σ.live
  | _,_,.trimmed _ _ _ => True
  | _,_,.fill h _ _ _ => h = σ.live
  | _,_,.dyed _ _ _ _ => True
  | _,_,.coat _ _ _ => True
  | _,_,.coated _ _ _ => True
  | _,_,.sampleMask h _ _ _ => h = σ.live
  | _,_,.selected h _ _ _ _ _ => h = σ.live
  | _,_,.fuseFull _ _ _ => True
  | _,_,.fuseMask _ _ => True
  | _,_,.sliceFull _ _ _ _ => True
  | _,_,.sliceMask _ _ _ _ _ => True
  | _,_,.sliceBase _ _ _ => True
  | _,_,.halfL _ _ _ _ => True
  | _,_,.halfR _ _ _ _ _ => True
  | _,_,.assembledL _ _ _ _ => True
  | _,_,.assembledR _ _ _ => True
  | _,_,.united _ => True
  | _,_,.suffix h _ _ _ => Sees σ h
  | _,_,.pick _ => True
  | _,_,.firstHit h _ _ => Sees σ h
  | _,_,.isSome => True
  | _,_,.atPoint h _ _ => Sees σ h
  | _,_,.atJob _ => True
  | _,_,.threshold h _ _ _ => Sees σ h
  | _,_,.later _ => True
  | _,_,.filter _ => True
  | _,_,.last => True
  | _,_,.probeFirst h _ _ _ _ => Sees σ h
  | _,_,.probeSecond h _ _ _ _ _ => Sees σ h
  | _,_,.probeHit h _ _ _ => Sees σ h
  | _,_,.probeValue => True
  | _,_,.probeL h _ _ _ => Sees σ h
  | _,_,.probeR h _ _ _ _ => Sees σ h
  | _,_,.both h _ _ => Sees σ h
  | _,_,.joinL h _ _ _ _ => Sees σ h
  | _,_,.joinR h _ _ _ _ _ => Sees σ h
  | _,_,.joinX h _ _ _ _ _ _ => Sees σ h
  | _,_,.joinY h _ _ _ _ _ _ _ => Sees σ h
  | _,_,.joinHit h _ _ _ _ _ => Sees σ h
  | _,_,.splitOn => True
  | _,_,.changeL h _ _ _ _ _ _ => Sees σ h
  | _,_,.changeR h _ _ _ _ _ _ _ => Sees σ h
  | _,_,.choice h _ _ _ _ _ => Sees σ h
  | _,_,.emitR h _ _ _ _ => Sees σ h
  | _,_,.emitL _ => True
  | _,_,.sendR h _ _ _ => Sees σ h
  | _,_,.sendL _ _ => True
  | _,_,.planL _ _ => True
  | _,_,.planR _ _ _ => True
  | _,_,.planned h _ _ _ => h = σ.live
  | _,_,.compiled _ _ _ => True
  | _,_,.compile h _ _ => h = σ.live
  | _,_,.cons _ => True
  | _,_,.listedL h _ _ => Sees σ h
  | _,_,.listedR _ => True
  | _,_,.partition _ _ => True
  | _,_,.divide _ _ _ _ _ h _ => h = σ.live
  | _,_,.madeL _ _ _ _ _ _ _ => True
  | _,_,.madeR _ _ _ _ _ _ => True
  | _,_,.height _ _ _ h _ _ _ _ => h = σ.live
  | _,_,.makeNode _ _ _ _ => True
  | _,_,.newHeight _ _ _ h _ _ _ _ _ _ => h = σ.live
  | _,_,.repaired _ _ _ _ _ => True
  | _,_,.editL h _ _ _ _ _ _ => Sees σ h
  | _,_,.editPoint _ _ _ h _ _ _ _ _ => h = σ.live
  | _,_,.editR _ _ _ _ _ _ => True
  | _,_,.rebuild _ _ _ h _ => h = σ.live
  | _,_,.moveL _ _ _ => True
  | _,_,.moveR _ _ _ => True
  | _,_,.sweepL g _ _ _ _ _ _ => Sees σ g
  | _,_,.sweepR g _ _ _ _ _ => Sees σ g
  | _,_,.collected h _ _ => Sees σ h
  | _,_,.reframed _ _ _ _ _ => True
  | _,_,.saved _ _ _ => True
  | _,_,.evacuated g _ _ _ => Sees σ g
  | _,_,.found _ _ _ h _ _ _ _ => h = σ.live
  | _,_,.popped _ _ _ _ _ => True
  | _,_,.updated _ _ _ => True
  | _,_,.carryJobs _ _ h _ _ _ _ => h = σ.live
  | _,_,.carryNext _ _ h _ _ _ => h = σ.live
  | _,_,.assignL _ => True
  | _,_,.assignR _ => True
  | _,_,.tabulate _ _ => True
  | _,_,.bisect _ => True
  | _,_,.cut _ => True
  | _,_,.sortL _ _ => True
  | _,_,.sortR _ => True
  | _,_,.map _ => True
  | _,_,.split _ => True
  | _,_,.select _ => True
  | _,_,.selectL _ _ _ => True
  | _,_,.selectR _ _ => True
  | _,_,.flatL _ _ => True
  | _,_,.flatR _ _ => True
  | _,_,.inject _ => True
  | _,_,.replaced => True
  | _,_,.inserted => True
  | _,_,.insertL _ _ => True
  | _,_,.insertR _ _ => True
  | _,_,.retire _ => True
  | _,_,.sorted _ _ => True
  | _,_,.keys _ _ => True
  | _,_,.spatial _ _ => True
  | _,_,.dictionary _ => True
  | _,_,.insertedAt _ _ _ _ => True
  | _,_,.retired _ _ _ _ _ => True
  | _,_,.assigned _ _ => True
  | _,_,.routed _ h _ _ => h = σ.live
  | _,_,.located _ h _ => h = σ.live
  | _,_,.removed _ _ h _ _ => h = σ.live
  | _,_,.ready _ _ _ _ _ => True
  | _,_,.final _ _ _ => True
  | _,_,.setup _ _ => σ.live = []
  | _,_,.opened _ _ _ => True
  | _,_,.reset _ => σ.live = []
  | _,_,.refresh _ _ => True
  | _,_,.width => True
  | _,_,.report => True
  | _,_,.started _ _ => σ.live = [] ∧ σ.cold = []
  | _,_,.staged _ s _ => s.mem = σ.live ∧ σ.cold = []
  | _,_,.start => σ.cold = []
  | _,_,.settle _ _ _ _ => σ.cold = []
  | _,_,.install _ dropped _ _ => dropped = σ.cold.length
  | _,_,.finish h _ _ _ _ dropped _ _ => h = σ.live ∧ dropped = σ.cold.length

def valueOK (σ : Banks τ) : (a : Port) → Payload τ a → Prop
  | .first,_ => True
  | .border,_ => True
  | .rope,v => v.mem = σ.live
  | .panel,v => v.mem = σ.live
  | .source,v => v.mem = σ.live
  | .tag,_ => True
  | .key,_ => True
  | .maybe,_ => True
  | .flag,_ => True
  | .value,_ => True
  | .choice,_ => True
  | .batch,_ => True
  | .median,_ => True
  | .table,v => v.mem = σ.live
  | .jobs,_ => True
  | .halves,_ => True
  | .region,v => v.mem = σ.live
  | .revision,v => v.mem = σ.live
  | .stack,v => v.mem = σ.live
  | .item,_ => True
  | .slots,_ => True
  | .tokens,_ => True
  | .split,_ => True
  | .tree,_ => True
  | .path,_ => True
  | .moved,_ => True
  | .routed,_ => True
  | .setup,_ => True
  | .operation,v => v.mem = σ.live
  | .depth,_ => True
  | .finished,v => v.state.mem = σ.live ∧ v.dropped = σ.cold.length
  | .number,_ => True

variable {a d : Port} {b c : Banks τ}

def instrOK (b : Banks τ) : Instr τ a → Prop
  | .go q => reqOK b q
  | .ret v => valueOK b _ v
  | .push q k => reqOK b q ∧ frameOK b k

def stackOK (b : Banks τ) : {a : Port} → Stack τ .finished a → Prop
  | _,.empty => True
  | _,.more k s => frameOK b k ∧ stackOK b s

def valid (b : Banks τ) : Config τ .finished → Prop
  | .live x s => instrOK b x ∧ stackOK b s
  | .halt v => valueOK b .finished v

attribute [local simp] reqOK frameOK valueOK instrOK

end Storage
end Engine
end Interval.Live
