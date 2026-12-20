module

public import Interval.FormatRequest

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

namespace Format

set_option maxHeartbeats 3000000

inductive Return where
  | boundary | balanceL | balanceR | increase | clipJoin | seam | cross | trimmed | fill | dyed | coat | coated | sampleMask | selected | fuseFull | fuseMask | sliceFull | sliceMask | sliceBase | halfL | halfR | assembledL | assembledR | united | suffix | pick | firstHit | isSome | atPoint | atJob | threshold | later | filter | last | probeFirst | probeSecond | probeHit | probeValue | probeL | probeR | both | joinL | joinR | joinX | joinY | joinHit | splitOn | changeL | changeR | choice | emitR | emitL | sendR | sendL | planL | planR | planned | compiled | compile | cons | listedL | listedR | partition | divide | madeL | madeR | height | makeNode | newHeight | repaired | editL | editPoint | editR | rebuild | moveL | moveR | sweepL | sweepR | collected | reframed | saved | evacuated | found | popped | updated | carryJobs | carryNext | assignL | assignR | tabulate | bisect | cut | sortL | sortR | map | split | select | selectL | selectR | flatL | flatR | inject | replaced | inserted | insertL | insertR | retire | sorted | keys | spatial | dictionary | insertedAt | retired | assigned | routed | located | removed | ready | final | setup | opened | reset | refresh | width | report | started | staged | start | settle | install | finish

def returnTable : List Return :=
  [.boundary,.balanceL,.balanceR,.increase,.clipJoin,.seam,
   .cross,.trimmed,.fill,.dyed,.coat,.coated,
   .sampleMask,.selected,.fuseFull,.fuseMask,.sliceFull,.sliceMask,
   .sliceBase,.halfL,.halfR,.assembledL,.assembledR,.united,
   .suffix,.pick,.firstHit,.isSome,.atPoint,.atJob,
   .threshold,.later,.filter,.last,.probeFirst,.probeSecond,
   .probeHit,.probeValue,.probeL,.probeR,.both,.joinL,
   .joinR,.joinX,.joinY,.joinHit,.splitOn,.changeL,
   .changeR,.choice,.emitR,.emitL,.sendR,.sendL,
   .planL,.planR,.planned,.compiled,.compile,.cons,
   .listedL,.listedR,.partition,.divide,.madeL,.madeR,
   .height,.makeNode,.newHeight,.repaired,.editL,.editPoint,
   .editR,.rebuild,.moveL,.moveR,.sweepL,.sweepR,
   .collected,.reframed,.saved,.evacuated,.found,.popped,
   .updated,.carryJobs,.carryNext,.assignL,.assignR,.tabulate,
   .bisect,.cut,.sortL,.sortR,.map,.split,
   .select,.selectL,.selectR,.flatL,.flatR,.inject,
   .replaced,.inserted,.insertL,.insertR,.retire,.sorted,
   .keys,.spatial,.dictionary,.insertedAt,.retired,.assigned,
   .routed,.located,.removed,.ready,.final,.setup,
   .opened,.reset,.refresh,.width,.report,.started,
   .staged,.start,.settle,.install,.finish]

theorem return_recover (i : Return) : returnTable[i.ctorIdx]? = some i := by
  cases i <;> rfl

theorem return_small (i : Return) : i.ctorIdx < 256 := by
  cases i <;> decide

def returnKey : Codec τ Return :=
  count.via Return.ctorIdx (by
    intro i j eq
    have h := return_recover i
    rw [eq,return_recover] at h
    exact Option.some.inj h.symm)

def Saved (τ : Domain) : Return → Type
  | .boundary => Point τ
  | .balanceL => Point τ × Ptr τ
  | .balanceR => Point τ × Ptr τ
  | .increase => Nat
  | .clipJoin => Bool × Point τ × Ptr τ
  | .seam => Heap τ × Point τ × Ptr τ × Ptr τ
  | .cross => Heap τ × Ptr τ × Ptr τ × Nat
  | .trimmed => Point τ × Ptr τ × Nat
  | .fill => Heap τ × Bool × Two τ × Value τ
  | .dyed => Bool × Point τ × Value τ × Nat
  | .coat => Point τ × Two τ × Value τ
  | .coated => Point τ × Ptr τ × Nat
  | .sampleMask => Heap τ × Point τ × Two τ × Two τ
  | .selected => Heap τ × Point τ × Two τ × Two τ × Tag τ × Nat
  | .fuseFull => Point τ × Two τ × Two τ
  | .fuseMask => Ptr τ × Nat
  | .sliceFull => Bool × Point τ × Ptr τ × Ptr τ
  | .sliceMask => Bool × Point τ × Ptr τ × Ptr τ × Nat
  | .sliceBase => Ptr τ × Ptr τ × Nat
  | .halfL => Point τ × Plan τ × Plan τ × Sources τ
  | .halfR => Point τ × Plan τ × Plan τ × Sources τ × Nat
  | .assembledL => Point τ × Plan τ × Sources τ × Nat
  | .assembledR => Point τ × Two τ × Nat
  | .united => Nat
  | .suffix => Heap τ × Point τ × Nat × Ptr τ
  | .pick => Tag τ
  | .firstHit => Heap τ × Ptr τ × Ptr τ
  | .isSome => Unit
  | .atPoint => Heap τ × Ptr τ × Point τ
  | .atJob => Point τ
  | .threshold => Heap τ × Ptr τ × Nat × Point τ
  | .later => Point τ
  | .filter => Point τ
  | .last => Unit
  | .probeFirst => Heap τ × Window τ × Window τ × Point τ × Point τ
  | .probeSecond => Heap τ × Window τ × Window τ × Point τ × Point τ × Value τ
  | .probeHit => Heap τ × Window τ × Point τ × Point τ
  | .probeValue => Unit
  | .probeL => Heap τ × Window τ × Point τ × Point τ
  | .probeR => Heap τ × Window τ × Point τ × Point τ × Value τ
  | .both => Heap τ × Window τ × Nat
  | .joinL => Heap τ × Window τ × Window τ × Point τ × Point τ
  | .joinR => Heap τ × Window τ × Window τ × Point τ × Point τ × Value τ
  | .joinX => Heap τ × Window τ × Window τ × Point τ × Point τ × Value τ × Value τ
  | .joinY => Heap τ × Window τ × Window τ × Point τ × Point τ × Value τ × Value τ × Value τ
  | .joinHit => Heap τ × Window τ × Window τ × Nat × Value τ × Value τ
  | .splitOn => Unit
  | .changeL => Heap τ × Window τ × Window τ × Ptr τ × Point τ × Point τ × Point τ
  | .changeR => Heap τ × Window τ × Window τ × Ptr τ × Point τ × Point τ × Point τ × Value τ
  | .choice => Heap τ × Test τ × Nat × Point τ × Point τ × Commands τ
  | .emitR => Heap τ × Test τ × Nat × Point τ × Point τ
  | .emitL => Nat
  | .sendR => Heap τ × Point τ × Nat × Ptr τ
  | .sendL => Nat × Nat
  | .planL => Nat × Nat
  | .planR => Point τ × Plan τ × Nat
  | .planned => Heap τ × Sources τ × Bool × Nat
  | .compiled => Bool × Nat × Nat
  | .compile => Heap τ × Sources τ × Bool
  | .cons => J τ
  | .listedL => Heap τ × Nat × Ptr τ
  | .listedR => Jobs τ
  | .partition => J τ × Bool
  | .divide => Params × Fence τ × Token τ × Tree τ × Tree τ × Heap τ × Base τ
  | .madeL => Params × Fence τ × Token τ × Tree τ × Jobs τ × Ptr τ × Base τ
  | .madeR => Params × Fence τ × Token τ × Rgn τ × Ptr τ × Nat
  | .height => Params × Fence τ × Token τ × Heap τ × Rgn τ × Rgn τ × Ptr τ × Nat
  | .makeNode => Token τ × Rgn τ × Rgn τ × Nat
  | .newHeight => Params × Fence τ × Token τ × Heap τ × Two τ × Ptr τ × Rgn τ × Rgn τ × Point τ × Nat
  | .repaired => Token τ × Rgn τ × Rgn τ × Point τ × Nat
  | .editL => Heap τ × Params × Fence τ × Token τ × Rgn τ × Base τ × Rgn τ
  | .editPoint => Params × Fence τ × Token τ × Heap τ × Rgn τ × Base τ × Rgn τ × Rgn τ × Nat
  | .editR => Params × Fence τ × Token τ × Rgn τ × Base τ × Rgn τ
  | .rebuild => Params × Fence τ × Tree τ × Heap τ × Base τ
  | .moveL => Token τ × Two τ × Rgn τ
  | .moveR => Token τ × Two τ × Rgn τ
  | .sweepL => Heap τ × Token τ × Tree τ × Two τ × Rgn τ × Ptr τ × Base τ
  | .sweepR => Heap τ × Token τ × Two τ × Ptr τ × Rgn τ × Nat
  | .collected => Heap τ × Nat × Ptr τ
  | .reframed => Params × Path × Tree τ × Nat × Rgn τ
  | .saved => Nat × Ptr τ × Nat
  | .evacuated => Heap τ × Tree τ × Nat × Rgn τ
  | .found => Params × Tree τ × J τ × Heap τ × Nat × Ptr τ × Nat × Rgn τ
  | .popped => Params × Tree τ × J τ × Nat × Rgn τ
  | .updated => Nat × Ptr τ × Nat
  | .carryJobs => Params × Tree τ × Heap τ × Nat × Jobs τ × Nat × Ptr τ
  | .carryNext => Params × Tree τ × Heap τ × Nat × Nat × Ptr τ
  | .assignL => Slots τ
  | .assignR => Slots τ
  | .tabulate => Params × J τ
  | .bisect => J τ
  | .cut => Nat
  | .sortL => Nat × Jobs τ
  | .sortR => Jobs τ
  | .map => Token τ
  | .split => Token τ
  | .select => Nat
  | .selectL => Nat × Token τ × Toks τ
  | .selectR => Token τ × Tree τ
  | .flatL => Token τ × Tree τ
  | .flatR => Toks τ × Token τ
  | .inject => Token τ
  | .replaced => Unit
  | .inserted => Unit
  | .insertL => Token τ × Tree τ
  | .insertR => Token τ × Tree τ
  | .retire => Tree τ
  | .sorted => Params × Jobs τ
  | .keys => Params × Jobs τ
  | .spatial => Params × Jobs τ
  | .dictionary => Tree τ
  | .insertedAt => Params × Tree τ × Slots τ × J τ
  | .retired => Params × Slots τ × J τ × Tree τ × Path
  | .assigned => Tree τ × Path
  | .routed => Params × Heap τ × Ptr τ × J τ
  | .located => Params × Heap τ × Ctl τ
  | .removed => Params × Tree τ × Heap τ × Ptr τ × J τ
  | .ready => Params × Tree τ × Slots τ × Jobs τ × Path
  | .final => Tree τ × Slots τ × Nat
  | .setup => Params × Jobs τ
  | .opened => Tree τ × Slots τ × Nat
  | .reset => Params
  | .refresh => Tree τ × Slots τ
  | .width => Unit
  | .report => Unit
  | .started => Params × Jobs τ
  | .staged => Params × Phys.State τ × Edit τ.T
  | .start => Unit
  | .settle => Params × Nat × Nat × Nat
  | .install => Nat × Nat × Ctl τ × Bool
  | .finish => Heap τ × Ctl τ × Nat × Nat × Nat × Nat × Ctl τ × Bool

def returnFormat (τ : Domain) : ∀ key, Codec τ (Saved τ key)
  | .boundary => point
  | .balanceL => (pair point pointer)
  | .balanceR => (pair point pointer)
  | .increase => count
  | .clipJoin => (pair flag (pair point pointer))
  | .seam => (pair bank (pair point (pair pointer pointer)))
  | .cross => (pair bank (pair pointer (pair pointer count)))
  | .trimmed => (pair point (pair pointer count))
  | .fill => (pair bank (pair flag (pair two value)))
  | .dyed => (pair flag (pair point (pair value count)))
  | .coat => (pair point (pair two value))
  | .coated => (pair point (pair pointer count))
  | .sampleMask => (pair bank (pair point (pair two two)))
  | .selected => (pair bank (pair point (pair two (pair two (pair tag count)))))
  | .fuseFull => (pair point (pair two two))
  | .fuseMask => (pair pointer count)
  | .sliceFull => (pair flag (pair point (pair pointer pointer)))
  | .sliceMask => (pair flag (pair point (pair pointer (pair pointer count))))
  | .sliceBase => (pair pointer (pair pointer count))
  | .halfL => (pair point (pair plan (pair plan sources)))
  | .halfR => (pair point (pair plan (pair plan (pair sources count))))
  | .assembledL => (pair point (pair plan (pair sources count)))
  | .assembledR => (pair point (pair two count))
  | .united => count
  | .suffix => (pair bank (pair point (pair count pointer)))
  | .pick => tag
  | .firstHit => (pair bank (pair pointer pointer))
  | .isSome => nil
  | .atPoint => (pair bank (pair pointer point))
  | .atJob => point
  | .threshold => (pair bank (pair pointer (pair count point)))
  | .later => point
  | .filter => point
  | .last => nil
  | .probeFirst => (pair bank (pair window (pair window (pair point point))))
  | .probeSecond => (pair bank (pair window (pair window (pair point (pair point value)))))
  | .probeHit => (pair bank (pair window (pair point point)))
  | .probeValue => nil
  | .probeL => (pair bank (pair window (pair point point)))
  | .probeR => (pair bank (pair window (pair point (pair point value))))
  | .both => (pair bank (pair window count))
  | .joinL => (pair bank (pair window (pair window (pair point point))))
  | .joinR => (pair bank (pair window (pair window (pair point (pair point value)))))
  | .joinX => (pair bank (pair window (pair window (pair point (pair point (pair value value))))))
  | .joinY => (pair bank (pair window (pair window (pair point (pair point (pair value (pair value value)))))))
  | .joinHit => (pair bank (pair window (pair window (pair count (pair value value)))))
  | .splitOn => nil
  | .changeL => (pair bank (pair window (pair window (pair pointer (pair point (pair point point))))))
  | .changeR => (pair bank (pair window (pair window (pair pointer (pair point (pair point (pair point value)))))))
  | .choice => (pair bank (pair test (pair count (pair point (pair point cmds)))))
  | .emitR => (pair bank (pair test (pair count (pair point point))))
  | .emitL => count
  | .sendR => (pair bank (pair point (pair count pointer)))
  | .sendL => (pair count count)
  | .planL => (pair count count)
  | .planR => (pair point (pair plan count))
  | .planned => (pair bank (pair sources (pair flag count)))
  | .compiled => (pair flag (pair count count))
  | .compile => (pair bank (pair sources flag))
  | .cons => job
  | .listedL => (pair bank (pair count pointer))
  | .listedR => jobs
  | .partition => (pair job flag)
  | .divide => (pair param (pair fence (pair token (pair tree (pair tree (pair bank base))))))
  | .madeL => (pair param (pair fence (pair token (pair tree (pair jobs (pair pointer base))))))
  | .madeR => (pair param (pair fence (pair token (pair region (pair pointer count)))))
  | .height => (pair param (pair fence (pair token (pair bank (pair region (pair region (pair pointer count)))))))
  | .makeNode => (pair token (pair region (pair region count)))
  | .newHeight => (pair param (pair fence (pair token (pair bank (pair two (pair pointer (pair region (pair region (pair point count)))))))))
  | .repaired => (pair token (pair region (pair region (pair point count))))
  | .editL => (pair bank (pair param (pair fence (pair token (pair region (pair base region))))))
  | .editPoint => (pair param (pair fence (pair token (pair bank (pair region (pair base (pair region (pair region count))))))))
  | .editR => (pair param (pair fence (pair token (pair region (pair base region)))))
  | .rebuild => (pair param (pair fence (pair tree (pair bank base))))
  | .moveL => (pair token (pair two region))
  | .moveR => (pair token (pair two region))
  | .sweepL => (pair bank (pair token (pair tree (pair two (pair region (pair pointer base))))))
  | .sweepR => (pair bank (pair token (pair two (pair pointer (pair region count)))))
  | .collected => (pair bank (pair count pointer))
  | .reframed => (pair param (pair (path false) (pair tree (pair count region))))
  | .saved => (pair count (pair pointer count))
  | .evacuated => (pair bank (pair tree (pair count region)))
  | .found => (pair param (pair tree (pair job (pair bank (pair count (pair pointer (pair count region)))))))
  | .popped => (pair param (pair tree (pair job (pair count region))))
  | .updated => (pair count (pair pointer count))
  | .carryJobs => (pair param (pair tree (pair bank (pair count (pair jobs (pair count pointer))))))
  | .carryNext => (pair param (pair tree (pair bank (pair count (pair count pointer)))))
  | .assignL => dict
  | .assignR => dict
  | .tabulate => (pair param job)
  | .bisect => job
  | .cut => count
  | .sortL => (pair count jobs)
  | .sortR => jobs
  | .map => token
  | .split => token
  | .select => count
  | .selectL => (pair count (pair token tokens))
  | .selectR => (pair token tree)
  | .flatL => (pair token tree)
  | .flatR => (pair tokens token)
  | .inject => token
  | .replaced => nil
  | .inserted => nil
  | .insertL => (pair token tree)
  | .insertR => (pair token tree)
  | .retire => tree
  | .sorted => (pair param jobs)
  | .keys => (pair param jobs)
  | .spatial => (pair param jobs)
  | .dictionary => tree
  | .insertedAt => (pair param (pair tree (pair dict job)))
  | .retired => (pair param (pair dict (pair job (pair tree (path true)))))
  | .assigned => (pair tree (path true))
  | .routed => (pair param (pair bank (pair pointer job)))
  | .located => (pair param (pair bank ctl))
  | .removed => (pair param (pair tree (pair bank (pair pointer job))))
  | .ready => (pair param (pair tree (pair dict (pair jobs (path true)))))
  | .final => (pair tree (pair dict count))
  | .setup => (pair param jobs)
  | .opened => (pair tree (pair dict count))
  | .reset => param
  | .refresh => (pair tree dict)
  | .width => nil
  | .report => nil
  | .started => (pair param jobs)
  | .staged => (pair param (pair state edit))
  | .start => nil
  | .settle => (pair param (pair count (pair count count)))
  | .install => (pair count (pair count (pair ctl flag)))
  | .finish => (pair bank (pair ctl (pair count (pair count (pair count (pair count (pair ctl flag)))))))

theorem return_room (p : Return) : (returnFormat τ p).size ≤ 512 := by
  cases p <;> simp only [returnFormat, pair, count, Codec.via, point, pointer, previous, base, sources,
    test, region, two, bank, tree, dict, flag, value, param, maybe, either, ctl, state, token,
    job, fence, window, tag, edit, cmds, tokens, jobs, key, Codec.inline,atom,nil,
    path,plan] <;> decide


end Format
end Engine
end Interval.Live
