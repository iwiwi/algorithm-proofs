module

public import Interval.HostLoad

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

namespace Host

/-- Four allocation sites. In particular assigning an existing
leaf, even to none, reserves no new cell. -/
def hole : Slots τ → Nat
  | .nil => 1
  | _ => 0

def tip : Tree τ → Nat
  | .empty => 1
  | _ => 0

def present : Tree τ → Nat
  | .empty => 0
  | .node .. => 1

def newEntry : {a : Port} → Req τ a → Nat
  | _,.first _ _ _ _ => 0
  | _,.border _ _ _ _ => 0
  | _,.meld _ _ _ _ _ => 0
  | _,.clip _ _ _ _ _ => 0
  | _,.merge _ _ _ _ => 0
  | _,.dye _ _ _ _ => 0
  | _,.spread _ _ _ _ _ => 0
  | _,.mask _ _ _ _ => 0
  | _,.fuse _ _ _ _ => 0
  | _,.slice _ _ _ _ => 0
  | _,.assemble _ _ _ => 0
  | _,.point _ _ _ _ => 0
  | _,.inverse _ _ _ _ _ _ => 0
  | _,.suffix _ _ _ _ _ => 0
  | _,.prefixPart _ _ _ _ _ => 0
  | _,.span _ _ _ _ _ => 0
  | _,.locate _ _ _ _ => 0
  | _,.earlier _ _ _ _ _ => 0
  | _,.tall _ _ _ => 0
  | _,.observe _ _ _ _ => 0
  | _,.seek _ _ _ _ => 0
  | _,.ask _ _ _ _ _ _ => 0
  | _,.probe _ _ _ _ _ => 0
  | _,.both _ _ _ _ _ _ => 0
  | _,.joinTest _ _ _ _ _ => 0
  | _,.changeTest _ _ _ _ _ _ _ => 0
  | _,.emit _ _ _ _ _ _ => 0
  | _,.send _ _ _ _ _ => 0
  | _,.plan _ _ _ => 0
  | _,.compile _ _ _ _ => 0
  | _,.repair _ _ _ _ _ _ => 0
  | _,.copy _ _ _ _ => 0
  | _,.append _ _ => 0
  | _,.enumerate _ _ _ => 0
  | _,.partition _ _ => 0
  | _,.construct _ _ _ _ _ _ => 0
  | _,.rejoin _ _ _ _ _ _ _ _ _ _ => 0
  | _,.revise _ _ _ _ _ _ _ => 0
  | _,.move _ _ _ _ _ _ _ => 0
  | _,.sweep _ _ _ _ _ => 0
  | _,.owns _ _ _ _ => 0
  | _,.collect _ _ _ => 0
  | _,.reframe _ _ _ _ _ _ => 0
  | _,.evacuate _ _ _ _ _ => 0
  | _,.pop _ _ _ _ _ _ => 0
  | _,.push _ _ _ _ _ _ => 0
  | _,.carry _ _ _ _ _ _ _ => 0
  | _,.lookup _ _ _ => 0
  | _,.assign s _ _ _ => hole s
  | _,.tabulate _ _ => 0
  | _,.bisect _ _ => 0
  | _,.weave _ _ => 0
  | _,.sort _ _ => 0
  | _,.map _ => 0
  | _,.split _ _ => 0
  | _,.select _ _ => 0
  | _,.flatten _ => 0
  | _,.concat _ _ => 0
  | _,.inject _ _ => 0
  | _,.replace _ _ => 0
  | _,.insert _ t => tip t
  | _,.retire _ _ => 0
  | _,.setup _ _ => 0
  | _,.route _ _ _ _ => 0
  | _,.stage _ _ _ _ => 0
  | _,.build _ _ => 0
  | _,.reset _ _ _ => 0
  | _,.refresh _ _ => 0
  | _,.width _ _ => 0
  | _,.read _ _ => 0
  | _,.init _ _ => 0
  | _,.edit _ _ _ => 0
  | _,.query _ => 0

def clearEntry : {a : Port} → Req τ a → Nat
  | _,.first _ _ _ _ => 0
  | _,.border _ _ _ _ => 0
  | _,.meld _ _ _ _ _ => 0
  | _,.clip _ _ _ _ _ => 0
  | _,.merge _ _ _ _ => 0
  | _,.dye _ _ _ _ => 0
  | _,.spread _ _ _ _ _ => 0
  | _,.mask _ _ _ _ => 0
  | _,.fuse _ _ _ _ => 0
  | _,.slice _ _ _ _ => 0
  | _,.assemble _ _ _ => 0
  | _,.point _ _ _ _ => 0
  | _,.inverse _ _ _ _ _ _ => 0
  | _,.suffix _ _ _ _ _ => 0
  | _,.prefixPart _ _ _ _ _ => 0
  | _,.span _ _ _ _ _ => 0
  | _,.locate _ _ _ _ => 0
  | _,.earlier _ _ _ _ _ => 0
  | _,.tall _ _ _ => 0
  | _,.observe _ _ _ _ => 0
  | _,.seek _ _ _ _ => 0
  | _,.ask _ _ _ _ _ _ => 0
  | _,.probe _ _ _ _ _ => 0
  | _,.both _ _ _ _ _ _ => 0
  | _,.joinTest _ _ _ _ _ => 0
  | _,.changeTest _ _ _ _ _ _ _ => 0
  | _,.emit _ _ _ _ _ _ => 0
  | _,.send _ _ _ _ _ => 0
  | _,.plan _ _ _ => 0
  | _,.compile _ _ _ _ => 0
  | _,.repair _ _ _ _ _ _ => 0
  | _,.copy _ _ _ _ => 0
  | _,.append _ _ => 0
  | _,.enumerate _ _ _ => 0
  | _,.partition _ _ => 0
  | _,.construct _ _ _ _ _ _ => 0
  | _,.rejoin _ _ _ _ _ _ _ _ _ _ => 0
  | _,.revise _ _ _ _ _ _ _ => 0
  | _,.move _ _ _ _ _ _ _ => 0
  | _,.sweep _ _ _ _ _ => 0
  | _,.owns _ _ _ _ => 0
  | _,.collect _ _ _ => 0
  | _,.reframe _ _ _ _ _ _ => 0
  | _,.evacuate _ _ _ _ _ => 0
  | _,.pop _ _ _ _ _ _ => 0
  | _,.push _ _ _ _ _ _ => 0
  | _,.carry _ _ _ _ _ _ _ => 0
  | _,.lookup _ _ _ => 0
  | _,.assign _ _ _ _ => 0
  | _,.tabulate _ _ => 0
  | _,.bisect _ _ => 0
  | _,.weave _ _ => 0
  | _,.sort _ _ => 0
  | _,.map _ => 0
  | _,.split _ _ => 0
  | _,.select _ _ => 0
  | _,.flatten _ => 0
  | _,.concat _ _ => 0
  | _,.inject _ _ => 0
  | _,.replace _ _ => 0
  | _,.insert _ _ => 0
  | _,.retire t _ => present t
  | _,.setup _ _ => 0
  | _,.route _ _ _ _ => 0
  | _,.stage _ _ _ _ => 0
  | _,.build _ _ => 0
  | _,.reset _ _ _ => 0
  | _,.refresh _ _ => 0
  | _,.width _ _ => 0
  | _,.read _ _ => 0
  | _,.init _ _ => 0
  | _,.edit _ _ _ => 0
  | _,.query _ => 0

def newReturn : {a d : Port} → Frame τ a d → Nat
  | _,_,.boundary _ => 0
  | _,_,.balanceL _ _ => 0
  | _,_,.balanceR _ _ => 0
  | _,_,.increase _ => 0
  | _,_,.clipJoin _ _ _ => 0
  | _,_,.seam _ _ _ _ => 0
  | _,_,.cross _ _ _ _ => 0
  | _,_,.trimmed _ _ _ => 0
  | _,_,.fill _ _ _ _ => 0
  | _,_,.dyed _ _ _ _ => 0
  | _,_,.coat _ _ _ => 0
  | _,_,.coated _ _ _ => 0
  | _,_,.sampleMask _ _ _ _ => 0
  | _,_,.selected _ _ _ _ _ _ => 0
  | _,_,.fuseFull _ _ _ => 0
  | _,_,.fuseMask _ _ => 0
  | _,_,.sliceFull _ _ _ _ => 0
  | _,_,.sliceMask _ _ _ _ _ => 0
  | _,_,.sliceBase _ _ _ => 0
  | _,_,.halfL _ _ _ _ => 0
  | _,_,.halfR _ _ _ _ _ => 0
  | _,_,.assembledL _ _ _ _ => 0
  | _,_,.assembledR _ _ _ => 0
  | _,_,.united _ => 0
  | _,_,.suffix _ _ _ _ => 0
  | _,_,.pick _ => 0
  | _,_,.firstHit _ _ _ => 0
  | _,_,.isSome => 0
  | _,_,.atPoint _ _ _ => 0
  | _,_,.atJob _ => 0
  | _,_,.threshold _ _ _ _ => 0
  | _,_,.later _ => 0
  | _,_,.filter _ => 0
  | _,_,.last => 0
  | _,_,.probeFirst _ _ _ _ _ => 0
  | _,_,.probeSecond _ _ _ _ _ _ => 0
  | _,_,.probeHit _ _ _ _ => 0
  | _,_,.probeValue => 0
  | _,_,.probeL _ _ _ _ => 0
  | _,_,.probeR _ _ _ _ _ => 0
  | _,_,.both _ _ _ => 0
  | _,_,.joinL _ _ _ _ _ => 0
  | _,_,.joinR _ _ _ _ _ _ => 0
  | _,_,.joinX _ _ _ _ _ _ _ => 0
  | _,_,.joinY _ _ _ _ _ _ _ _ => 0
  | _,_,.joinHit _ _ _ _ _ _ => 0
  | _,_,.splitOn => 0
  | _,_,.changeL _ _ _ _ _ _ _ => 0
  | _,_,.changeR _ _ _ _ _ _ _ _ => 0
  | _,_,.choice _ _ _ _ _ _ => 0
  | _,_,.emitR _ _ _ _ _ => 0
  | _,_,.emitL _ => 0
  | _,_,.sendR _ _ _ _ => 0
  | _,_,.sendL _ _ => 0
  | _,_,.planL _ _ => 0
  | _,_,.planR _ _ _ => 0
  | _,_,.planned _ _ _ _ => 0
  | _,_,.compiled _ _ _ => 0
  | _,_,.compile _ _ _ => 0
  | _,_,.cons _ => 0
  | _,_,.listedL _ _ _ => 0
  | _,_,.listedR _ => 0
  | _,_,.partition _ _ => 0
  | _,_,.divide _ _ _ _ _ _ _ => 0
  | _,_,.madeL _ _ _ _ _ _ _ => 0
  | _,_,.madeR _ _ _ _ _ _ => 0
  | _,_,.height _ _ _ _ _ _ _ _ => 0
  | _,_,.makeNode _ _ _ _ => 0
  | _,_,.newHeight _ _ _ _ _ _ _ _ _ _ => 0
  | _,_,.repaired _ _ _ _ _ => 0
  | _,_,.editL _ _ _ _ _ _ _ => 0
  | _,_,.editPoint _ _ _ _ _ _ _ _ _ => 0
  | _,_,.editR _ _ _ _ _ _ => 0
  | _,_,.rebuild _ _ _ _ _ => 0
  | _,_,.moveL _ _ _ => 0
  | _,_,.moveR _ _ _ => 0
  | _,_,.sweepL _ _ _ _ _ _ _ => 0
  | _,_,.sweepR _ _ _ _ _ _ => 0
  | _,_,.collected _ _ _ => 0
  | _,_,.reframed _ _ _ _ _ => 0
  | _,_,.saved _ _ _ => 0
  | _,_,.evacuated _ _ _ _ => 0
  | _,_,.found _ _ _ _ _ _ _ _ => 0
  | _,_,.popped _ _ _ _ _ => 0
  | _,_,.updated _ _ _ => 0
  | _,_,.carryJobs _ _ _ _ _ _ _ => 0
  | _,_,.carryNext _ _ _ _ _ _ => 0
  | _,_,.assignL _ => 0
  | _,_,.assignR _ => 0
  | _,_,.tabulate _ _ => 0
  | _,_,.bisect _ => 0
  | _,_,.cut _ => 0
  | _,_,.sortL _ _ => 0
  | _,_,.sortR _ => 0
  | _,_,.map _ => 0
  | _,_,.split _ => 0
  | _,_,.select _ => 0
  | _,_,.selectL _ _ _ => 0
  | _,_,.selectR _ _ => 1
  | _,_,.flatL _ _ => 0
  | _,_,.flatR _ _ => 0
  | _,_,.inject _ => 0
  | _,_,.replaced => 0
  | _,_,.inserted => 0
  | _,_,.insertL _ _ => 1
  | _,_,.insertR _ _ => 1
  | _,_,.retire _ => 0
  | _,_,.sorted _ _ => 0
  | _,_,.keys _ _ => 0
  | _,_,.spatial _ _ => 0
  | _,_,.dictionary _ => 0
  | _,_,.insertedAt _ _ _ _ => 0
  | _,_,.retired _ _ _ _ _ => 0
  | _,_,.assigned _ _ => 0
  | _,_,.routed _ _ _ _ => 0
  | _,_,.located _ _ _ => 0
  | _,_,.removed _ _ _ _ _ => 0
  | _,_,.ready _ _ _ _ _ => 0
  | _,_,.final _ _ _ => 0
  | _,_,.setup _ _ => 0
  | _,_,.opened _ _ _ => 0
  | _,_,.reset _ => 0
  | _,_,.refresh _ _ => 0
  | _,_,.width => 0
  | _,_,.report => 0
  | _,_,.started _ _ => 0
  | _,_,.staged _ _ _ => 0
  | _,_,.start => 0
  | _,_,.settle _ _ _ _ => 0
  | _,_,.install _ _ _ _ => 0
  | _,_,.finish _ _ _ _ _ _ _ _ => 0

def fresh : Config τ .finished → Nat
  | .live (.go q) _ => newEntry q
  | .live (.ret _) (.more k _) => newReturn k
  | _ => 0

def release : Config τ .finished → Nat
  | .live (.go q) _ => clearEntry q
  | _ => 0

/-- The transition equation is local. Counters here are observers,
and no program receives any of them. -/
structure Accounting (l r : Load) (i j : Nat) : Prop where
  cells : l.live + i = r.live + j
  pending : r.due + j ≤ l.due
  births : i ≤ 1
  drops : j ≤ 1

theorem unchanged (p : Load) : Accounting p p 0 0 :=
  ⟨rfl,Nat.le_refl _,Nat.zero_le _,Nat.zero_le _⟩

theorem Accounting.hold {l r : Load} {i j : Nat} (h : Accounting l r i j) (p : Load) :
    Accounting (l.add p) (r.add p) i j := by
  obtain ⟨a,b,c,d⟩ := h
  exact ⟨by simp only [Load.add]; omega,by simp only [Load.add]; omega,c,d⟩

attribute [local simp] newEntry clearEntry newReturn

end Host
end Engine
end Interval.Live
