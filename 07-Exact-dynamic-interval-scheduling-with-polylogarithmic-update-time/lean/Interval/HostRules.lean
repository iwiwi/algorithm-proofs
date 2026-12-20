module

public import Interval.HostEvents

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

namespace Host

def ready : {a : Port} → Req τ a → Prop
  | _,.first _ _ _ _ => True
  | _,.border _ _ _ _ => True
  | _,.meld _ _ _ _ _ => True
  | _,.clip _ _ _ _ _ => True
  | _,.merge _ _ _ _ => True
  | _,.dye _ _ _ _ => True
  | _,.spread _ _ _ _ _ => True
  | _,.mask _ _ _ _ => True
  | _,.fuse _ _ _ _ => True
  | _,.slice _ _ _ _ => True
  | _,.assemble _ _ _ => True
  | _,.point _ _ _ _ => True
  | _,.inverse _ _ _ _ _ _ => True
  | _,.suffix _ _ _ _ _ => True
  | _,.prefixPart _ _ _ _ _ => True
  | _,.span _ _ _ _ _ => True
  | _,.locate _ _ _ _ => True
  | _,.earlier _ _ _ _ _ => True
  | _,.tall _ _ _ => True
  | _,.observe _ _ _ _ => True
  | _,.seek _ _ _ _ => True
  | _,.ask _ _ _ _ _ _ => True
  | _,.probe _ _ _ _ _ => True
  | _,.both _ _ _ _ _ _ => True
  | _,.joinTest _ _ _ _ _ => True
  | _,.changeTest _ _ _ _ _ _ _ => True
  | _,.emit _ _ _ _ _ _ => True
  | _,.send _ _ _ _ _ => True
  | _,.plan _ _ _ => True
  | _,.compile _ _ _ _ => True
  | _,.repair _ _ _ _ _ _ => True
  | _,.copy _ _ _ _ => True
  | _,.append _ _ => True
  | _,.enumerate _ _ _ => True
  | _,.partition _ _ => True
  | _,.construct _ _ _ _ _ _ => True
  | _,.rejoin _ _ _ _ _ _ _ _ _ _ => True
  | _,.revise _ _ _ _ _ _ _ => True
  | _,.move _ _ _ _ _ _ _ => True
  | _,.sweep _ _ _ _ _ => True
  | _,.owns _ _ _ _ => True
  | _,.collect _ _ _ => True
  | _,.reframe _ _ _ _ _ _ => True
  | _,.evacuate _ _ _ _ _ => True
  | _,.pop _ _ _ _ _ _ => True
  | _,.push _ _ _ _ _ _ => True
  | _,.carry _ _ _ _ _ _ _ => True
  | _,.lookup _ _ _ => True
  | _,.assign s _ d _ => Shape d s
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
  | _,.route w t s _ => t.balanced ∧ Shape w.w s
  | _,.stage w _ s _ => s.tree.balanced ∧ Shape w.w s.slots
  | _,.build _ _ => True
  | _,.reset _ _ _ => True
  | _,.refresh _ _ => True
  | _,.width _ _ => True
  | _,.read _ _ => True
  | _,.init _ _ => True
  | _,.edit w s _ => s.ctl.tree.balanced ∧ Shape (effective w).w s.ctl.slots
  | _,.query _ => True

def expects : {a d : Port} → Frame τ a d → Payload τ a → Prop
  | _,_,.boundary _,_ => True
  | _,_,.balanceL _ _,_ => True
  | _,_,.balanceR _ _,_ => True
  | _,_,.increase _,_ => True
  | _,_,.clipJoin _ _ _,_ => True
  | _,_,.seam _ _ _ _,_ => True
  | _,_,.cross _ _ _ _,_ => True
  | _,_,.trimmed _ _ _,_ => True
  | _,_,.fill _ _ _ _,_ => True
  | _,_,.dyed _ _ _ _,_ => True
  | _,_,.coat _ _ _,_ => True
  | _,_,.coated _ _ _,_ => True
  | _,_,.sampleMask _ _ _ _,_ => True
  | _,_,.selected _ _ _ _ _ _,_ => True
  | _,_,.fuseFull _ _ _,_ => True
  | _,_,.fuseMask _ _,_ => True
  | _,_,.sliceFull _ _ _ _,_ => True
  | _,_,.sliceMask _ _ _ _ _,_ => True
  | _,_,.sliceBase _ _ _,_ => True
  | _,_,.halfL _ _ _ _,_ => True
  | _,_,.halfR _ _ _ _ _,_ => True
  | _,_,.assembledL _ _ _ _,_ => True
  | _,_,.assembledR _ _ _,_ => True
  | _,_,.united _,_ => True
  | _,_,.suffix _ _ _ _,_ => True
  | _,_,.pick _,_ => True
  | _,_,.firstHit _ _ _,_ => True
  | _,_,.isSome,_ => True
  | _,_,.atPoint _ _ _,_ => True
  | _,_,.atJob _,_ => True
  | _,_,.threshold _ _ _ _,_ => True
  | _,_,.later _,_ => True
  | _,_,.filter _,_ => True
  | _,_,.last,_ => True
  | _,_,.probeFirst _ _ _ _ _,_ => True
  | _,_,.probeSecond _ _ _ _ _ _,_ => True
  | _,_,.probeHit _ _ _ _,_ => True
  | _,_,.probeValue,_ => True
  | _,_,.probeL _ _ _ _,_ => True
  | _,_,.probeR _ _ _ _ _,_ => True
  | _,_,.both _ _ _,_ => True
  | _,_,.joinL _ _ _ _ _,_ => True
  | _,_,.joinR _ _ _ _ _ _,_ => True
  | _,_,.joinX _ _ _ _ _ _ _,_ => True
  | _,_,.joinY _ _ _ _ _ _ _ _,_ => True
  | _,_,.joinHit _ _ _ _ _ _,_ => True
  | _,_,.splitOn,_ => True
  | _,_,.changeL _ _ _ _ _ _ _,_ => True
  | _,_,.changeR _ _ _ _ _ _ _ _,_ => True
  | _,_,.choice _ _ _ _ _ _,_ => True
  | _,_,.emitR _ _ _ _ _,_ => True
  | _,_,.emitL _,_ => True
  | _,_,.sendR _ _ _ _,_ => True
  | _,_,.sendL _ _,_ => True
  | _,_,.planL _ _,_ => True
  | _,_,.planR _ _ _,_ => True
  | _,_,.planned _ _ _ _,_ => True
  | _,_,.compiled _ _ _,_ => True
  | _,_,.compile _ _ _,_ => True
  | _,_,.cons _,_ => True
  | _,_,.listedL _ _ _,_ => True
  | _,_,.listedR _,_ => True
  | _,_,.partition _ _,_ => True
  | _,_,.divide _ _ _ _ _ _ _,_ => True
  | _,_,.madeL _ _ _ _ _ _ _,_ => True
  | _,_,.madeR _ _ _ _ _ _,_ => True
  | _,_,.height _ _ _ _ _ _ _ _,_ => True
  | _,_,.makeNode _ _ _ _,_ => True
  | _,_,.newHeight _ _ _ _ _ _ _ _ _ _,_ => True
  | _,_,.repaired _ _ _ _ _,_ => True
  | _,_,.editL _ _ _ _ _ _ _,_ => True
  | _,_,.editPoint _ _ _ _ _ _ _ _ _,_ => True
  | _,_,.editR _ _ _ _ _ _,_ => True
  | _,_,.rebuild _ _ _ _ _,_ => True
  | _,_,.moveL _ _ _,_ => True
  | _,_,.moveR _ _ _,_ => True
  | _,_,.sweepL _ _ _ _ _ _ _,_ => True
  | _,_,.sweepR _ _ _ _ _ _,_ => True
  | _,_,.collected _ _ _,_ => True
  | _,_,.reframed _ _ _ _ _,_ => True
  | _,_,.saved _ _ _,_ => True
  | _,_,.evacuated _ _ _ _,_ => True
  | _,_,.found _ _ _ _ _ _ _ _,_ => True
  | _,_,.popped _ _ _ _ _,_ => True
  | _,_,.updated _ _ _,_ => True
  | _,_,.carryJobs _ _ _ _ _ _ _,_ => True
  | _,_,.carryNext _ _ _ _ _ _,_ => True
  | _,_,.assignL _,_ => True
  | _,_,.assignR _,_ => True
  | _,_,.tabulate w _,out => Shape w.w out
  | _,_,.bisect _,_ => True
  | _,_,.cut _,_ => True
  | _,_,.sortL _ _,_ => True
  | _,_,.sortR _,_ => True
  | _,_,.map _,_ => True
  | _,_,.split _,_ => True
  | _,_,.select _,_ => True
  | _,_,.selectL _ _ _,_ => True
  | _,_,.selectR _ _,_ => True
  | _,_,.flatL _ _,_ => True
  | _,_,.flatR _ _,_ => True
  | _,_,.inject _,_ => True
  | _,_,.replaced,_ => True
  | _,_,.inserted,_ => True
  | _,_,.insertL _ _,_ => True
  | _,_,.insertR _ _,_ => True
  | _,_,.retire _,_ => True
  | _,_,.sorted _ _,_ => True
  | _,_,.keys _ _,_ => True
  | _,_,.spatial _ _,_ => True
  | _,_,.dictionary _,_ => True
  | _,_,.insertedAt w t s _,out => Shape w.w s ∧ fringe t out.2 = fringe out.1 out.2
  | _,_,.retired w s _ _ _,_ => Shape w.w s
  | _,_,.assigned _ _,_ => True
  | _,_,.routed _ _ _ _,_ => True
  | _,_,.located w _ c,_ => Shape w.w c.slots
  | _,_,.removed _ _ _ _ _,_ => True
  | _,_,.ready _ _ _ _ _,_ => True
  | _,_,.final _ _ _,_ => True
  | _,_,.setup _ _,_ => True
  | _,_,.opened _ _ _,_ => True
  | _,_,.reset _,_ => True
  | _,_,.refresh _ _,_ => True
  | _,_,.width,_ => True
  | _,_,.report,_ => True
  | _,_,.started _ _,_ => True
  | _,_,.staged w s _,out => s.ctl.tree.balanced ∧ Shape (parameters w out).w s.ctl.slots
  | _,_,.start,_ => True
  | _,_,.settle _ _ _ _,_ => True
  | _,_,.install _ _ _ _,_ => True
  | _,_,.finish _ _ _ _ _ _ _ _,_ => True

variable {a d : Port} {q : Req τ a} {k : Frame τ a d}

def Safe : Instr τ a → Prop
  | .go r => ready r
  | .ret _ => True
  | .push r f => ready r ∧ ∀ v n h, Trip (program τ) (.go r) v n h → expects f v

structure Starts (q : Req τ a) : Prop where
  step : Accounting (request q) (command (dispatch q)) (newEntry q) (clearEntry q)
  nextSafe : Safe (dispatch q)

structure Returns (k : Frame τ a d) (v : Payload τ a) : Prop where
  step : Accounting ((result a v).add (frame k)) (command (resume k v)) (newReturn k) 0
  nextSafe : Safe (resume k v)

theorem noChange (x : Load) (y : Load) (e : x = y) : Accounting x y 0 0 :=
  e ▸ unchanged x

theorem compatible (v : Payload τ .moved) (t : Tree τ) (i : J τ) (bal : t.balanced)
    {n h : Nat} (r : Trip (program τ) (.go (.insert (finish i) t)) v n h) :
    fringe t v.2 = fringe v.1 v.2 := by
  rw [value_of r (insert_ok _ bal).2]
  exact keeps (finish i) t

theorem tabulated (w : Params) (xs : Jobs τ) {s : Slots τ} {n h : Nat}
    (r : Trip (program τ) (.go (.tabulate w xs)) s n h) : Shape w.w s := by
  rw [value_of r (tabulate_ok ..).2,(Eval.tabulate_ok ..).eq]
  exact dictionary_shape ..

theorem adjusted (w : Params) {v n h : Nat}
    (r : Trip (program τ) (.go (.width w.n w.w)) v n h) :
    parameters w v = effective w := by
  rw [value_of r (width_ok ..),parameters_ok,(Eval.param_ok w).eq]

attribute [local simp] ready expects

end Host
end Engine
end Interval.Live
