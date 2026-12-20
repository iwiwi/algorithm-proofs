module

public import Interval.FormatReturn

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

def returnPack : (Σ a b, Frame τ a b) → Sigma (Saved τ)
  | ⟨_,_,.boundary a0⟩ => ⟨.boundary,a0⟩
  | ⟨_,_,.balanceL a0 a1⟩ => ⟨.balanceL,(a0,a1)⟩
  | ⟨_,_,.balanceR a0 a1⟩ => ⟨.balanceR,(a0,a1)⟩
  | ⟨_,_,.increase a0⟩ => ⟨.increase,a0⟩
  | ⟨_,_,.clipJoin a0 a1 a2⟩ => ⟨.clipJoin,(a0,a1,a2)⟩
  | ⟨_,_,.seam a0 a1 a2 a3⟩ => ⟨.seam,(a0,a1,a2,a3)⟩
  | ⟨_,_,.cross a0 a1 a2 a3⟩ => ⟨.cross,(a0,a1,a2,a3)⟩
  | ⟨_,_,.trimmed a0 a1 a2⟩ => ⟨.trimmed,(a0,a1,a2)⟩
  | ⟨_,_,.fill a0 a1 a2 a3⟩ => ⟨.fill,(a0,a1,a2,a3)⟩
  | ⟨_,_,.dyed a0 a1 a2 a3⟩ => ⟨.dyed,(a0,a1,a2,a3)⟩
  | ⟨_,_,.coat a0 a1 a2⟩ => ⟨.coat,(a0,a1,a2)⟩
  | ⟨_,_,.coated a0 a1 a2⟩ => ⟨.coated,(a0,a1,a2)⟩
  | ⟨_,_,.sampleMask a0 a1 a2 a3⟩ => ⟨.sampleMask,(a0,a1,a2,a3)⟩
  | ⟨_,_,.selected a0 a1 a2 a3 a4 a5⟩ => ⟨.selected,(a0,a1,a2,a3,a4,a5)⟩
  | ⟨_,_,.fuseFull a0 a1 a2⟩ => ⟨.fuseFull,(a0,a1,a2)⟩
  | ⟨_,_,.fuseMask a0 a1⟩ => ⟨.fuseMask,(a0,a1)⟩
  | ⟨_,_,.sliceFull a0 a1 a2 a3⟩ => ⟨.sliceFull,(a0,a1,a2,a3)⟩
  | ⟨_,_,.sliceMask a0 a1 a2 a3 a4⟩ => ⟨.sliceMask,(a0,a1,a2,a3,a4)⟩
  | ⟨_,_,.sliceBase a0 a1 a2⟩ => ⟨.sliceBase,(a0,a1,a2)⟩
  | ⟨_,_,.halfL a0 a1 a2 a3⟩ => ⟨.halfL,(a0,a1,a2,a3)⟩
  | ⟨_,_,.halfR a0 a1 a2 a3 a4⟩ => ⟨.halfR,(a0,a1,a2,a3,a4)⟩
  | ⟨_,_,.assembledL a0 a1 a2 a3⟩ => ⟨.assembledL,(a0,a1,a2,a3)⟩
  | ⟨_,_,.assembledR a0 a1 a2⟩ => ⟨.assembledR,(a0,a1,a2)⟩
  | ⟨_,_,.united a0⟩ => ⟨.united,a0⟩
  | ⟨_,_,.suffix a0 a1 a2 a3⟩ => ⟨.suffix,(a0,a1,a2,a3)⟩
  | ⟨_,_,.pick a0⟩ => ⟨.pick,a0⟩
  | ⟨_,_,.firstHit a0 a1 a2⟩ => ⟨.firstHit,(a0,a1,a2)⟩
  | ⟨_,_,.isSome⟩ => ⟨.isSome,()⟩
  | ⟨_,_,.atPoint a0 a1 a2⟩ => ⟨.atPoint,(a0,a1,a2)⟩
  | ⟨_,_,.atJob a0⟩ => ⟨.atJob,a0⟩
  | ⟨_,_,.threshold a0 a1 a2 a3⟩ => ⟨.threshold,(a0,a1,a2,a3)⟩
  | ⟨_,_,.later a0⟩ => ⟨.later,a0⟩
  | ⟨_,_,.filter a0⟩ => ⟨.filter,a0⟩
  | ⟨_,_,.last⟩ => ⟨.last,()⟩
  | ⟨_,_,.probeFirst a0 a1 a2 a3 a4⟩ => ⟨.probeFirst,(a0,a1,a2,a3,a4)⟩
  | ⟨_,_,.probeSecond a0 a1 a2 a3 a4 a5⟩ => ⟨.probeSecond,(a0,a1,a2,a3,a4,a5)⟩
  | ⟨_,_,.probeHit a0 a1 a2 a3⟩ => ⟨.probeHit,(a0,a1,a2,a3)⟩
  | ⟨_,_,.probeValue⟩ => ⟨.probeValue,()⟩
  | ⟨_,_,.probeL a0 a1 a2 a3⟩ => ⟨.probeL,(a0,a1,a2,a3)⟩
  | ⟨_,_,.probeR a0 a1 a2 a3 a4⟩ => ⟨.probeR,(a0,a1,a2,a3,a4)⟩
  | ⟨_,_,.both a0 a1 a2⟩ => ⟨.both,(a0,a1,a2)⟩
  | ⟨_,_,.joinL a0 a1 a2 a3 a4⟩ => ⟨.joinL,(a0,a1,a2,a3,a4)⟩
  | ⟨_,_,.joinR a0 a1 a2 a3 a4 a5⟩ => ⟨.joinR,(a0,a1,a2,a3,a4,a5)⟩
  | ⟨_,_,.joinX a0 a1 a2 a3 a4 a5 a6⟩ => ⟨.joinX,(a0,a1,a2,a3,a4,a5,a6)⟩
  | ⟨_,_,.joinY a0 a1 a2 a3 a4 a5 a6 a7⟩ => ⟨.joinY,(a0,a1,a2,a3,a4,a5,a6,a7)⟩
  | ⟨_,_,.joinHit a0 a1 a2 a3 a4 a5⟩ => ⟨.joinHit,(a0,a1,a2,a3,a4,a5)⟩
  | ⟨_,_,.splitOn⟩ => ⟨.splitOn,()⟩
  | ⟨_,_,.changeL a0 a1 a2 a3 a4 a5 a6⟩ => ⟨.changeL,(a0,a1,a2,a3,a4,a5,a6)⟩
  | ⟨_,_,.changeR a0 a1 a2 a3 a4 a5 a6 a7⟩ => ⟨.changeR,(a0,a1,a2,a3,a4,a5,a6,a7)⟩
  | ⟨_,_,.choice a0 a1 a2 a3 a4 a5⟩ => ⟨.choice,(a0,a1,a2,a3,a4,a5)⟩
  | ⟨_,_,.emitR a0 a1 a2 a3 a4⟩ => ⟨.emitR,(a0,a1,a2,a3,a4)⟩
  | ⟨_,_,.emitL a0⟩ => ⟨.emitL,a0⟩
  | ⟨_,_,.sendR a0 a1 a2 a3⟩ => ⟨.sendR,(a0,a1,a2,a3)⟩
  | ⟨_,_,.sendL a0 a1⟩ => ⟨.sendL,(a0,a1)⟩
  | ⟨_,_,.planL a0 a1⟩ => ⟨.planL,(a0,a1)⟩
  | ⟨_,_,.planR a0 a1 a2⟩ => ⟨.planR,(a0,a1,a2)⟩
  | ⟨_,_,.planned a0 a1 a2 a3⟩ => ⟨.planned,(a0,a1,a2,a3)⟩
  | ⟨_,_,.compiled a0 a1 a2⟩ => ⟨.compiled,(a0,a1,a2)⟩
  | ⟨_,_,.compile a0 a1 a2⟩ => ⟨.compile,(a0,a1,a2)⟩
  | ⟨_,_,.cons a0⟩ => ⟨.cons,a0⟩
  | ⟨_,_,.listedL a0 a1 a2⟩ => ⟨.listedL,(a0,a1,a2)⟩
  | ⟨_,_,.listedR a0⟩ => ⟨.listedR,a0⟩
  | ⟨_,_,.partition a0 a1⟩ => ⟨.partition,(a0,a1)⟩
  | ⟨_,_,.divide a0 a1 a2 a3 a4 a5 a6⟩ => ⟨.divide,(a0,a1,a2,a3,a4,a5,a6)⟩
  | ⟨_,_,.madeL a0 a1 a2 a3 a4 a5 a6⟩ => ⟨.madeL,(a0,a1,a2,a3,a4,a5,a6)⟩
  | ⟨_,_,.madeR a0 a1 a2 a3 a4 a5⟩ => ⟨.madeR,(a0,a1,a2,a3,a4,a5)⟩
  | ⟨_,_,.height a0 a1 a2 a3 a4 a5 a6 a7⟩ => ⟨.height,(a0,a1,a2,a3,a4,a5,a6,a7)⟩
  | ⟨_,_,.makeNode a0 a1 a2 a3⟩ => ⟨.makeNode,(a0,a1,a2,a3)⟩
  | ⟨_,_,.newHeight a0 a1 a2 a3 a4 a5 a6 a7 a8 a9⟩ => ⟨.newHeight,(a0,a1,a2,a3,a4,a5,a6,a7,a8,a9)⟩
  | ⟨_,_,.repaired a0 a1 a2 a3 a4⟩ => ⟨.repaired,(a0,a1,a2,a3,a4)⟩
  | ⟨_,_,.editL a0 a1 a2 a3 a4 a5 a6⟩ => ⟨.editL,(a0,a1,a2,a3,a4,a5,a6)⟩
  | ⟨_,_,.editPoint a0 a1 a2 a3 a4 a5 a6 a7 a8⟩ => ⟨.editPoint,(a0,a1,a2,a3,a4,a5,a6,a7,a8)⟩
  | ⟨_,_,.editR a0 a1 a2 a3 a4 a5⟩ => ⟨.editR,(a0,a1,a2,a3,a4,a5)⟩
  | ⟨_,_,.rebuild a0 a1 a2 a3 a4⟩ => ⟨.rebuild,(a0,a1,a2,a3,a4)⟩
  | ⟨_,_,.moveL a0 a1 a2⟩ => ⟨.moveL,(a0,a1,a2)⟩
  | ⟨_,_,.moveR a0 a1 a2⟩ => ⟨.moveR,(a0,a1,a2)⟩
  | ⟨_,_,.sweepL a0 a1 a2 a3 a4 a5 a6⟩ => ⟨.sweepL,(a0,a1,a2,a3,a4,a5,a6)⟩
  | ⟨_,_,.sweepR a0 a1 a2 a3 a4 a5⟩ => ⟨.sweepR,(a0,a1,a2,a3,a4,a5)⟩
  | ⟨_,_,.collected a0 a1 a2⟩ => ⟨.collected,(a0,a1,a2)⟩
  | ⟨_,_,.reframed a0 a1 a2 a3 a4⟩ => ⟨.reframed,(a0,a1,a2,a3,a4)⟩
  | ⟨_,_,.saved a0 a1 a2⟩ => ⟨.saved,(a0,a1,a2)⟩
  | ⟨_,_,.evacuated a0 a1 a2 a3⟩ => ⟨.evacuated,(a0,a1,a2,a3)⟩
  | ⟨_,_,.found a0 a1 a2 a3 a4 a5 a6 a7⟩ => ⟨.found,(a0,a1,a2,a3,a4,a5,a6,a7)⟩
  | ⟨_,_,.popped a0 a1 a2 a3 a4⟩ => ⟨.popped,(a0,a1,a2,a3,a4)⟩
  | ⟨_,_,.updated a0 a1 a2⟩ => ⟨.updated,(a0,a1,a2)⟩
  | ⟨_,_,.carryJobs a0 a1 a2 a3 a4 a5 a6⟩ => ⟨.carryJobs,(a0,a1,a2,a3,a4,a5,a6)⟩
  | ⟨_,_,.carryNext a0 a1 a2 a3 a4 a5⟩ => ⟨.carryNext,(a0,a1,a2,a3,a4,a5)⟩
  | ⟨_,_,.assignL a0⟩ => ⟨.assignL,a0⟩
  | ⟨_,_,.assignR a0⟩ => ⟨.assignR,a0⟩
  | ⟨_,_,.tabulate a0 a1⟩ => ⟨.tabulate,(a0,a1)⟩
  | ⟨_,_,.bisect a0⟩ => ⟨.bisect,a0⟩
  | ⟨_,_,.cut a0⟩ => ⟨.cut,a0⟩
  | ⟨_,_,.sortL a0 a1⟩ => ⟨.sortL,(a0,a1)⟩
  | ⟨_,_,.sortR a0⟩ => ⟨.sortR,a0⟩
  | ⟨_,_,.map a0⟩ => ⟨.map,a0⟩
  | ⟨_,_,.split a0⟩ => ⟨.split,a0⟩
  | ⟨_,_,.select a0⟩ => ⟨.select,a0⟩
  | ⟨_,_,.selectL a0 a1 a2⟩ => ⟨.selectL,(a0,a1,a2)⟩
  | ⟨_,_,.selectR a0 a1⟩ => ⟨.selectR,(a0,a1)⟩
  | ⟨_,_,.flatL a0 a1⟩ => ⟨.flatL,(a0,a1)⟩
  | ⟨_,_,.flatR a0 a1⟩ => ⟨.flatR,(a0,a1)⟩
  | ⟨_,_,.inject a0⟩ => ⟨.inject,a0⟩
  | ⟨_,_,.replaced⟩ => ⟨.replaced,()⟩
  | ⟨_,_,.inserted⟩ => ⟨.inserted,()⟩
  | ⟨_,_,.insertL a0 a1⟩ => ⟨.insertL,(a0,a1)⟩
  | ⟨_,_,.insertR a0 a1⟩ => ⟨.insertR,(a0,a1)⟩
  | ⟨_,_,.retire a0⟩ => ⟨.retire,a0⟩
  | ⟨_,_,.sorted a0 a1⟩ => ⟨.sorted,(a0,a1)⟩
  | ⟨_,_,.keys a0 a1⟩ => ⟨.keys,(a0,a1)⟩
  | ⟨_,_,.spatial a0 a1⟩ => ⟨.spatial,(a0,a1)⟩
  | ⟨_,_,.dictionary a0⟩ => ⟨.dictionary,a0⟩
  | ⟨_,_,.insertedAt a0 a1 a2 a3⟩ => ⟨.insertedAt,(a0,a1,a2,a3)⟩
  | ⟨_,_,.retired a0 a1 a2 a3 a4⟩ => ⟨.retired,(a0,a1,a2,a3,a4)⟩
  | ⟨_,_,.assigned a0 a1⟩ => ⟨.assigned,(a0,a1)⟩
  | ⟨_,_,.routed a0 a1 a2 a3⟩ => ⟨.routed,(a0,a1,a2,a3)⟩
  | ⟨_,_,.located a0 a1 a2⟩ => ⟨.located,(a0,a1,a2)⟩
  | ⟨_,_,.removed a0 a1 a2 a3 a4⟩ => ⟨.removed,(a0,a1,a2,a3,a4)⟩
  | ⟨_,_,.ready a0 a1 a2 a3 a4⟩ => ⟨.ready,(a0,a1,a2,a3,a4)⟩
  | ⟨_,_,.final a0 a1 a2⟩ => ⟨.final,(a0,a1,a2)⟩
  | ⟨_,_,.setup a0 a1⟩ => ⟨.setup,(a0,a1)⟩
  | ⟨_,_,.opened a0 a1 a2⟩ => ⟨.opened,(a0,a1,a2)⟩
  | ⟨_,_,.reset a0⟩ => ⟨.reset,a0⟩
  | ⟨_,_,.refresh a0 a1⟩ => ⟨.refresh,(a0,a1)⟩
  | ⟨_,_,.width⟩ => ⟨.width,()⟩
  | ⟨_,_,.report⟩ => ⟨.report,()⟩
  | ⟨_,_,.started a0 a1⟩ => ⟨.started,(a0,a1)⟩
  | ⟨_,_,.staged a0 a1 a2⟩ => ⟨.staged,(a0,a1,a2)⟩
  | ⟨_,_,.start⟩ => ⟨.start,()⟩
  | ⟨_,_,.settle a0 a1 a2 a3⟩ => ⟨.settle,(a0,a1,a2,a3)⟩
  | ⟨_,_,.install a0 a1 a2 a3⟩ => ⟨.install,(a0,a1,a2,a3)⟩
  | ⟨_,_,.finish a0 a1 a2 a3 a4 a5 a6 a7⟩ => ⟨.finish,(a0,a1,a2,a3,a4,a5,a6,a7)⟩

def returnOpen : Sigma (Saved τ) → (Σ a b, Frame τ a b)
  | ⟨.boundary,a0⟩ => ⟨_,_,.boundary a0⟩
  | ⟨.balanceL,(a0,a1)⟩ => ⟨_,_,.balanceL a0 a1⟩
  | ⟨.balanceR,(a0,a1)⟩ => ⟨_,_,.balanceR a0 a1⟩
  | ⟨.increase,a0⟩ => ⟨_,_,.increase a0⟩
  | ⟨.clipJoin,(a0,a1,a2)⟩ => ⟨_,_,.clipJoin a0 a1 a2⟩
  | ⟨.seam,(a0,a1,a2,a3)⟩ => ⟨_,_,.seam a0 a1 a2 a3⟩
  | ⟨.cross,(a0,a1,a2,a3)⟩ => ⟨_,_,.cross a0 a1 a2 a3⟩
  | ⟨.trimmed,(a0,a1,a2)⟩ => ⟨_,_,.trimmed a0 a1 a2⟩
  | ⟨.fill,(a0,a1,a2,a3)⟩ => ⟨_,_,.fill a0 a1 a2 a3⟩
  | ⟨.dyed,(a0,a1,a2,a3)⟩ => ⟨_,_,.dyed a0 a1 a2 a3⟩
  | ⟨.coat,(a0,a1,a2)⟩ => ⟨_,_,.coat a0 a1 a2⟩
  | ⟨.coated,(a0,a1,a2)⟩ => ⟨_,_,.coated a0 a1 a2⟩
  | ⟨.sampleMask,(a0,a1,a2,a3)⟩ => ⟨_,_,.sampleMask a0 a1 a2 a3⟩
  | ⟨.selected,(a0,a1,a2,a3,a4,a5)⟩ => ⟨_,_,.selected a0 a1 a2 a3 a4 a5⟩
  | ⟨.fuseFull,(a0,a1,a2)⟩ => ⟨_,_,.fuseFull a0 a1 a2⟩
  | ⟨.fuseMask,(a0,a1)⟩ => ⟨_,_,.fuseMask a0 a1⟩
  | ⟨.sliceFull,(a0,a1,a2,a3)⟩ => ⟨_,_,.sliceFull a0 a1 a2 a3⟩
  | ⟨.sliceMask,(a0,a1,a2,a3,a4)⟩ => ⟨_,_,.sliceMask a0 a1 a2 a3 a4⟩
  | ⟨.sliceBase,(a0,a1,a2)⟩ => ⟨_,_,.sliceBase a0 a1 a2⟩
  | ⟨.halfL,(a0,a1,a2,a3)⟩ => ⟨_,_,.halfL a0 a1 a2 a3⟩
  | ⟨.halfR,(a0,a1,a2,a3,a4)⟩ => ⟨_,_,.halfR a0 a1 a2 a3 a4⟩
  | ⟨.assembledL,(a0,a1,a2,a3)⟩ => ⟨_,_,.assembledL a0 a1 a2 a3⟩
  | ⟨.assembledR,(a0,a1,a2)⟩ => ⟨_,_,.assembledR a0 a1 a2⟩
  | ⟨.united,a0⟩ => ⟨_,_,.united a0⟩
  | ⟨.suffix,(a0,a1,a2,a3)⟩ => ⟨_,_,.suffix a0 a1 a2 a3⟩
  | ⟨.pick,a0⟩ => ⟨_,_,.pick a0⟩
  | ⟨.firstHit,(a0,a1,a2)⟩ => ⟨_,_,.firstHit a0 a1 a2⟩
  | ⟨.isSome,()⟩ => ⟨_,_,.isSome⟩
  | ⟨.atPoint,(a0,a1,a2)⟩ => ⟨_,_,.atPoint a0 a1 a2⟩
  | ⟨.atJob,a0⟩ => ⟨_,_,.atJob a0⟩
  | ⟨.threshold,(a0,a1,a2,a3)⟩ => ⟨_,_,.threshold a0 a1 a2 a3⟩
  | ⟨.later,a0⟩ => ⟨_,_,.later a0⟩
  | ⟨.filter,a0⟩ => ⟨_,_,.filter a0⟩
  | ⟨.last,()⟩ => ⟨_,_,.last⟩
  | ⟨.probeFirst,(a0,a1,a2,a3,a4)⟩ => ⟨_,_,.probeFirst a0 a1 a2 a3 a4⟩
  | ⟨.probeSecond,(a0,a1,a2,a3,a4,a5)⟩ => ⟨_,_,.probeSecond a0 a1 a2 a3 a4 a5⟩
  | ⟨.probeHit,(a0,a1,a2,a3)⟩ => ⟨_,_,.probeHit a0 a1 a2 a3⟩
  | ⟨.probeValue,()⟩ => ⟨_,_,.probeValue⟩
  | ⟨.probeL,(a0,a1,a2,a3)⟩ => ⟨_,_,.probeL a0 a1 a2 a3⟩
  | ⟨.probeR,(a0,a1,a2,a3,a4)⟩ => ⟨_,_,.probeR a0 a1 a2 a3 a4⟩
  | ⟨.both,(a0,a1,a2)⟩ => ⟨_,_,.both a0 a1 a2⟩
  | ⟨.joinL,(a0,a1,a2,a3,a4)⟩ => ⟨_,_,.joinL a0 a1 a2 a3 a4⟩
  | ⟨.joinR,(a0,a1,a2,a3,a4,a5)⟩ => ⟨_,_,.joinR a0 a1 a2 a3 a4 a5⟩
  | ⟨.joinX,(a0,a1,a2,a3,a4,a5,a6)⟩ => ⟨_,_,.joinX a0 a1 a2 a3 a4 a5 a6⟩
  | ⟨.joinY,(a0,a1,a2,a3,a4,a5,a6,a7)⟩ => ⟨_,_,.joinY a0 a1 a2 a3 a4 a5 a6 a7⟩
  | ⟨.joinHit,(a0,a1,a2,a3,a4,a5)⟩ => ⟨_,_,.joinHit a0 a1 a2 a3 a4 a5⟩
  | ⟨.splitOn,()⟩ => ⟨_,_,.splitOn⟩
  | ⟨.changeL,(a0,a1,a2,a3,a4,a5,a6)⟩ => ⟨_,_,.changeL a0 a1 a2 a3 a4 a5 a6⟩
  | ⟨.changeR,(a0,a1,a2,a3,a4,a5,a6,a7)⟩ => ⟨_,_,.changeR a0 a1 a2 a3 a4 a5 a6 a7⟩
  | ⟨.choice,(a0,a1,a2,a3,a4,a5)⟩ => ⟨_,_,.choice a0 a1 a2 a3 a4 a5⟩
  | ⟨.emitR,(a0,a1,a2,a3,a4)⟩ => ⟨_,_,.emitR a0 a1 a2 a3 a4⟩
  | ⟨.emitL,a0⟩ => ⟨_,_,.emitL a0⟩
  | ⟨.sendR,(a0,a1,a2,a3)⟩ => ⟨_,_,.sendR a0 a1 a2 a3⟩
  | ⟨.sendL,(a0,a1)⟩ => ⟨_,_,.sendL a0 a1⟩
  | ⟨.planL,(a0,a1)⟩ => ⟨_,_,.planL a0 a1⟩
  | ⟨.planR,(a0,a1,a2)⟩ => ⟨_,_,.planR a0 a1 a2⟩
  | ⟨.planned,(a0,a1,a2,a3)⟩ => ⟨_,_,.planned a0 a1 a2 a3⟩
  | ⟨.compiled,(a0,a1,a2)⟩ => ⟨_,_,.compiled a0 a1 a2⟩
  | ⟨.compile,(a0,a1,a2)⟩ => ⟨_,_,.compile a0 a1 a2⟩
  | ⟨.cons,a0⟩ => ⟨_,_,.cons a0⟩
  | ⟨.listedL,(a0,a1,a2)⟩ => ⟨_,_,.listedL a0 a1 a2⟩
  | ⟨.listedR,a0⟩ => ⟨_,_,.listedR a0⟩
  | ⟨.partition,(a0,a1)⟩ => ⟨_,_,.partition a0 a1⟩
  | ⟨.divide,(a0,a1,a2,a3,a4,a5,a6)⟩ => ⟨_,_,.divide a0 a1 a2 a3 a4 a5 a6⟩
  | ⟨.madeL,(a0,a1,a2,a3,a4,a5,a6)⟩ => ⟨_,_,.madeL a0 a1 a2 a3 a4 a5 a6⟩
  | ⟨.madeR,(a0,a1,a2,a3,a4,a5)⟩ => ⟨_,_,.madeR a0 a1 a2 a3 a4 a5⟩
  | ⟨.height,(a0,a1,a2,a3,a4,a5,a6,a7)⟩ => ⟨_,_,.height a0 a1 a2 a3 a4 a5 a6 a7⟩
  | ⟨.makeNode,(a0,a1,a2,a3)⟩ => ⟨_,_,.makeNode a0 a1 a2 a3⟩
  | ⟨.newHeight,(a0,a1,a2,a3,a4,a5,a6,a7,a8,a9)⟩ => ⟨_,_,.newHeight a0 a1 a2 a3 a4 a5 a6 a7 a8 a9⟩
  | ⟨.repaired,(a0,a1,a2,a3,a4)⟩ => ⟨_,_,.repaired a0 a1 a2 a3 a4⟩
  | ⟨.editL,(a0,a1,a2,a3,a4,a5,a6)⟩ => ⟨_,_,.editL a0 a1 a2 a3 a4 a5 a6⟩
  | ⟨.editPoint,(a0,a1,a2,a3,a4,a5,a6,a7,a8)⟩ => ⟨_,_,.editPoint a0 a1 a2 a3 a4 a5 a6 a7 a8⟩
  | ⟨.editR,(a0,a1,a2,a3,a4,a5)⟩ => ⟨_,_,.editR a0 a1 a2 a3 a4 a5⟩
  | ⟨.rebuild,(a0,a1,a2,a3,a4)⟩ => ⟨_,_,.rebuild a0 a1 a2 a3 a4⟩
  | ⟨.moveL,(a0,a1,a2)⟩ => ⟨_,_,.moveL a0 a1 a2⟩
  | ⟨.moveR,(a0,a1,a2)⟩ => ⟨_,_,.moveR a0 a1 a2⟩
  | ⟨.sweepL,(a0,a1,a2,a3,a4,a5,a6)⟩ => ⟨_,_,.sweepL a0 a1 a2 a3 a4 a5 a6⟩
  | ⟨.sweepR,(a0,a1,a2,a3,a4,a5)⟩ => ⟨_,_,.sweepR a0 a1 a2 a3 a4 a5⟩
  | ⟨.collected,(a0,a1,a2)⟩ => ⟨_,_,.collected a0 a1 a2⟩
  | ⟨.reframed,(a0,a1,a2,a3,a4)⟩ => ⟨_,_,.reframed a0 a1 a2 a3 a4⟩
  | ⟨.saved,(a0,a1,a2)⟩ => ⟨_,_,.saved a0 a1 a2⟩
  | ⟨.evacuated,(a0,a1,a2,a3)⟩ => ⟨_,_,.evacuated a0 a1 a2 a3⟩
  | ⟨.found,(a0,a1,a2,a3,a4,a5,a6,a7)⟩ => ⟨_,_,.found a0 a1 a2 a3 a4 a5 a6 a7⟩
  | ⟨.popped,(a0,a1,a2,a3,a4)⟩ => ⟨_,_,.popped a0 a1 a2 a3 a4⟩
  | ⟨.updated,(a0,a1,a2)⟩ => ⟨_,_,.updated a0 a1 a2⟩
  | ⟨.carryJobs,(a0,a1,a2,a3,a4,a5,a6)⟩ => ⟨_,_,.carryJobs a0 a1 a2 a3 a4 a5 a6⟩
  | ⟨.carryNext,(a0,a1,a2,a3,a4,a5)⟩ => ⟨_,_,.carryNext a0 a1 a2 a3 a4 a5⟩
  | ⟨.assignL,a0⟩ => ⟨_,_,.assignL a0⟩
  | ⟨.assignR,a0⟩ => ⟨_,_,.assignR a0⟩
  | ⟨.tabulate,(a0,a1)⟩ => ⟨_,_,.tabulate a0 a1⟩
  | ⟨.bisect,a0⟩ => ⟨_,_,.bisect a0⟩
  | ⟨.cut,a0⟩ => ⟨_,_,.cut a0⟩
  | ⟨.sortL,(a0,a1)⟩ => ⟨_,_,.sortL a0 a1⟩
  | ⟨.sortR,a0⟩ => ⟨_,_,.sortR a0⟩
  | ⟨.map,a0⟩ => ⟨_,_,.map a0⟩
  | ⟨.split,a0⟩ => ⟨_,_,.split a0⟩
  | ⟨.select,a0⟩ => ⟨_,_,.select a0⟩
  | ⟨.selectL,(a0,a1,a2)⟩ => ⟨_,_,.selectL a0 a1 a2⟩
  | ⟨.selectR,(a0,a1)⟩ => ⟨_,_,.selectR a0 a1⟩
  | ⟨.flatL,(a0,a1)⟩ => ⟨_,_,.flatL a0 a1⟩
  | ⟨.flatR,(a0,a1)⟩ => ⟨_,_,.flatR a0 a1⟩
  | ⟨.inject,a0⟩ => ⟨_,_,.inject a0⟩
  | ⟨.replaced,()⟩ => ⟨_,_,.replaced⟩
  | ⟨.inserted,()⟩ => ⟨_,_,.inserted⟩
  | ⟨.insertL,(a0,a1)⟩ => ⟨_,_,.insertL a0 a1⟩
  | ⟨.insertR,(a0,a1)⟩ => ⟨_,_,.insertR a0 a1⟩
  | ⟨.retire,a0⟩ => ⟨_,_,.retire a0⟩
  | ⟨.sorted,(a0,a1)⟩ => ⟨_,_,.sorted a0 a1⟩
  | ⟨.keys,(a0,a1)⟩ => ⟨_,_,.keys a0 a1⟩
  | ⟨.spatial,(a0,a1)⟩ => ⟨_,_,.spatial a0 a1⟩
  | ⟨.dictionary,a0⟩ => ⟨_,_,.dictionary a0⟩
  | ⟨.insertedAt,(a0,a1,a2,a3)⟩ => ⟨_,_,.insertedAt a0 a1 a2 a3⟩
  | ⟨.retired,(a0,a1,a2,a3,a4)⟩ => ⟨_,_,.retired a0 a1 a2 a3 a4⟩
  | ⟨.assigned,(a0,a1)⟩ => ⟨_,_,.assigned a0 a1⟩
  | ⟨.routed,(a0,a1,a2,a3)⟩ => ⟨_,_,.routed a0 a1 a2 a3⟩
  | ⟨.located,(a0,a1,a2)⟩ => ⟨_,_,.located a0 a1 a2⟩
  | ⟨.removed,(a0,a1,a2,a3,a4)⟩ => ⟨_,_,.removed a0 a1 a2 a3 a4⟩
  | ⟨.ready,(a0,a1,a2,a3,a4)⟩ => ⟨_,_,.ready a0 a1 a2 a3 a4⟩
  | ⟨.final,(a0,a1,a2)⟩ => ⟨_,_,.final a0 a1 a2⟩
  | ⟨.setup,(a0,a1)⟩ => ⟨_,_,.setup a0 a1⟩
  | ⟨.opened,(a0,a1,a2)⟩ => ⟨_,_,.opened a0 a1 a2⟩
  | ⟨.reset,a0⟩ => ⟨_,_,.reset a0⟩
  | ⟨.refresh,(a0,a1)⟩ => ⟨_,_,.refresh a0 a1⟩
  | ⟨.width,()⟩ => ⟨_,_,.width⟩
  | ⟨.report,()⟩ => ⟨_,_,.report⟩
  | ⟨.started,(a0,a1)⟩ => ⟨_,_,.started a0 a1⟩
  | ⟨.staged,(a0,a1,a2)⟩ => ⟨_,_,.staged a0 a1 a2⟩
  | ⟨.start,()⟩ => ⟨_,_,.start⟩
  | ⟨.settle,(a0,a1,a2,a3)⟩ => ⟨_,_,.settle a0 a1 a2 a3⟩
  | ⟨.install,(a0,a1,a2,a3)⟩ => ⟨_,_,.install a0 a1 a2 a3⟩
  | ⟨.finish,(a0,a1,a2,a3,a4,a5,a6,a7)⟩ => ⟨_,_,.finish a0 a1 a2 a3 a4 a5 a6 a7⟩

theorem return_read (x : Σ a b, Frame τ a b) : returnOpen (returnPack x) = x := by
  obtain ⟨a,b,q⟩ := x
  cases q <;> rfl

def frame (τ : Domain) : Codec τ (Σ a b, Frame τ a b) :=
  (tagged returnKey (returnFormat τ) 512 return_room).via returnPack (by
    intro x y eq
    rw [← return_read x,eq,return_read])

theorem frame_bill {a b : Port} (x : Frame τ a b) :
    (frame τ).rent ⟨a,b,x⟩ = x.buffers := by
  cases x with
  | boundary _ => rfl
  | balanceL _ _ => rfl
  | balanceR _ _ => rfl
  | increase _ => rfl
  | clipJoin _ _ _ => rfl
  | seam _ _ _ _ => rfl
  | cross _ _ _ _ => rfl
  | trimmed _ _ _ => rfl
  | fill _ _ _ _ => rfl
  | dyed _ _ _ _ => rfl
  | coat _ _ _ => rfl
  | coated _ _ _ => rfl
  | sampleMask _ _ _ _ => rfl
  | selected _ _ _ _ _ _ => rfl
  | fuseFull _ _ _ => rfl
  | fuseMask _ _ => rfl
  | sliceFull _ _ _ _ => rfl
  | sliceMask _ _ _ _ _ => rfl
  | sliceBase _ _ _ => rfl
  | halfL _ a1 a2 _ =>
    change 0+((0+(planCells a1+(planCells a2+0)))) = planCells a1+planCells a2
    simp
  | halfR _ a1 a2 _ _ =>
    change 0+((0+(planCells a1+(planCells a2+(0+0))))) = planCells a1+planCells a2
    simp
  | assembledL _ a1 _ _ =>
    change 0+((0+(planCells a1+(0+0)))) = planCells a1
    simp
  | assembledR _ _ _ => rfl
  | united _ => rfl
  | suffix _ _ _ _ => rfl
  | pick _ => rfl
  | firstHit _ _ _ => rfl
  | isSome => rfl
  | atPoint _ _ _ => rfl
  | atJob _ => rfl
  | threshold _ _ _ _ => rfl
  | later _ => rfl
  | filter _ => rfl
  | last => rfl
  | probeFirst _ _ _ _ _ => rfl
  | probeSecond _ _ _ _ _ _ => rfl
  | probeHit _ _ _ _ => rfl
  | probeValue => rfl
  | probeL _ _ _ _ => rfl
  | probeR _ _ _ _ _ => rfl
  | both _ _ _ => rfl
  | joinL _ _ _ _ _ => rfl
  | joinR _ _ _ _ _ _ => rfl
  | joinX _ _ _ _ _ _ _ => rfl
  | joinY _ _ _ _ _ _ _ _ => rfl
  | joinHit _ _ _ _ _ _ => rfl
  | splitOn => rfl
  | changeL _ _ _ _ _ _ _ => rfl
  | changeR _ _ _ _ _ _ _ _ => rfl
  | choice _ _ _ _ _ a5 =>
    change 0+((0+(0+(0+(0+(0+a5.length)))))) = a5.length
    simp
  | emitR _ _ _ _ _ => rfl
  | emitL _ => rfl
  | sendR _ _ _ _ => rfl
  | sendL _ _ => rfl
  | planL _ _ => rfl
  | planR _ a1 _ =>
    change 0+((0+(planCells a1+0))) = planCells a1
    simp
  | planned _ _ _ _ => rfl
  | compiled _ _ _ => rfl
  | compile _ _ _ => rfl
  | cons _ => rfl
  | listedL _ _ _ => rfl
  | listedR a0 =>
    change 0+(a0.length) = a0.length
    simp
  | partition _ _ => rfl
  | divide _ _ _ _ _ _ _ => rfl
  | madeL _ _ _ _ a4 _ _ =>
    change 0+((0+(0+(0+(0+(a4.length+(0+0))))))) = a4.length
    simp
  | madeR _ _ _ _ _ _ => rfl
  | height _ _ _ _ _ _ _ _ => rfl
  | makeNode _ _ _ _ => rfl
  | newHeight _ _ _ _ _ _ _ _ _ _ => rfl
  | repaired _ _ _ _ _ => rfl
  | editL _ _ _ _ _ _ _ => rfl
  | editPoint _ _ _ _ _ _ _ _ _ => rfl
  | editR _ _ _ _ _ _ => rfl
  | rebuild _ _ _ _ _ => rfl
  | moveL _ _ _ => rfl
  | moveR _ _ _ => rfl
  | sweepL _ _ _ _ _ _ _ => rfl
  | sweepR _ _ _ _ _ _ => rfl
  | collected _ _ _ => rfl
  | reframed _ _ _ _ _ => rfl
  | saved _ _ _ => rfl
  | evacuated _ _ _ _ => rfl
  | found _ _ _ _ _ _ _ _ => rfl
  | popped _ _ _ _ _ => rfl
  | updated _ _ _ => rfl
  | carryJobs _ _ _ _ a4 _ _ =>
    change 0+((0+(0+(0+(0+(a4.length+(0+0))))))) = a4.length
    simp
  | carryNext _ _ _ _ _ _ => rfl
  | assignL _ => rfl
  | assignR _ => rfl
  | tabulate _ _ => rfl
  | bisect _ => rfl
  | cut _ => rfl
  | sortL _ a1 =>
    change 0+((0+a1.length)) = a1.length
    simp
  | sortR a0 =>
    change 0+(a0.length) = a0.length
    simp
  | map _ => rfl
  | split _ => rfl
  | select _ => rfl
  | selectL _ _ a2 =>
    change 0+((0+(0+a2.length))) = a2.length
    simp
  | selectR _ _ => rfl
  | flatL _ _ => rfl
  | flatR a0 _ =>
    change 0+((a0.length+0)) = a0.length
    simp
  | inject _ => rfl
  | replaced => rfl
  | inserted => rfl
  | insertL _ _ => rfl
  | insertR _ _ => rfl
  | retire _ => rfl
  | sorted _ a1 =>
    change 0+((0+a1.length)) = a1.length
    simp
  | keys _ a1 =>
    change 0+((0+a1.length)) = a1.length
    simp
  | spatial _ a1 =>
    change 0+((0+a1.length)) = a1.length
    simp
  | dictionary _ => rfl
  | insertedAt _ _ _ _ => rfl
  | retired _ _ _ _ a4 =>
    change 0+((0+(0+(0+(0+a4.length))))) = a4.length
    simp
  | assigned _ a1 =>
    change 0+((0+a1.length)) = a1.length
    simp
  | routed _ _ _ _ => rfl
  | located _ _ _ => rfl
  | removed _ _ _ _ _ => rfl
  | ready _ _ _ a3 a4 =>
    change 0+((0+(0+(0+(a3.length+a4.length))))) = a3.length+a4.length
    simp
  | final _ _ _ => rfl
  | setup _ a1 =>
    change 0+((0+a1.length)) = a1.length
    simp
  | opened _ _ _ => rfl
  | reset _ => rfl
  | refresh _ _ => rfl
  | width => rfl
  | report => rfl
  | started _ a1 =>
    change 0+((0+a1.length)) = a1.length
    simp
  | staged _ _ _ => rfl
  | start => rfl
  | settle _ _ _ _ => rfl
  | install _ _ _ _ => rfl
  | finish _ _ _ _ _ _ _ _ => rfl


end Format
end Engine
end Interval.Live
