module

public import Interval.StepEntry

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

inductive Frame (τ : Domain) : Port → Port → Type where
  -- AVL and assembly
  | boundary (k : Point τ) : Frame τ .border .border
  | balanceL (k : Point τ) (p : Ptr τ) : Frame τ .rope .rope
  | balanceR (k : Point τ) (p : Ptr τ) : Frame τ .rope .rope
  | increase (n : Nat) : Frame τ .rope .rope
  | clipJoin (right : Bool) (k : Point τ) (p : Ptr τ) : Frame τ .rope .rope
  | seam (h : Heap τ) (k : Point τ) (p : Ptr τ) (q : Ptr τ) : Frame τ .first .rope
  | cross (h : Heap τ) (p : Ptr τ) (q : Ptr τ) (n : Nat) : Frame τ .border .rope
  | trimmed (k : Point τ) (p : Ptr τ) (n : Nat) : Frame τ .rope .rope
  | fill (h : Heap τ) (right : Bool) (p : Two τ) (v : Value τ) : Frame τ .border .rope
  | dyed (right : Bool) (k : Point τ) (v : Value τ) (n : Nat) : Frame τ .rope .rope
  | coat (k : Point τ) (q : Two τ) (v : Value τ) : Frame τ .rope .rope
  | coated (k : Point τ) (p : Ptr τ) (n : Nat) : Frame τ .rope .rope
  | sampleMask (h : Heap τ) (k : Point τ) (p : Two τ) (q : Two τ) : Frame τ .first .rope
  | selected (h : Heap τ) (k : Point τ) (p : Two τ) (q : Two τ) (a : Tag τ) (n : Nat) : Frame τ .first .rope
  | fuseFull (k : Point τ) (p : Two τ) (q : Two τ) : Frame τ .rope .panel
  | fuseMask (full : Ptr τ) (n : Nat) : Frame τ .rope .panel
  | sliceFull (right : Bool) (k : Point τ) (mask : Ptr τ) (base : Ptr τ) : Frame τ .rope .source
  | sliceMask (right : Bool) (k : Point τ) (full : Ptr τ) (base : Ptr τ) (n : Nat) : Frame τ .rope .source
  | sliceBase (mask : Ptr τ) (full : Ptr τ) (n : Nat) : Frame τ .rope .source
  | halfL (k : Point τ) (l : Plan τ) (r : Plan τ) (s : Sources τ) : Frame τ .source .panel
  | halfR (k : Point τ) (l : Plan τ) (r : Plan τ) (left : Sources τ) (n : Nat) : Frame τ .source .panel
  | assembledL (k : Point τ) (r : Plan τ) (other : Sources τ) (n : Nat) : Frame τ .panel .panel
  | assembledR (k : Point τ) (left : Two τ) (n : Nat) : Frame τ .panel .panel
  | united (n : Nat) : Frame τ .panel .panel
  -- Search
  | suffix (h : Heap τ) (y : Point τ) (n : Nat) (p : Ptr τ) : Frame τ .tag .tag
  | pick (v : Tag τ) : Frame τ .tag .tag
  | firstHit (h : Heap τ) (p : Ptr τ) (q : Ptr τ) : Frame τ .maybe .flag
  | isSome : Frame τ .maybe .flag
  | atPoint (h : Heap τ) (s : Ptr τ) (x : Point τ) : Frame τ .tag .value
  | atJob (x : Point τ) : Frame τ .maybe .value
  | threshold (h : Heap τ) (s : Ptr τ) (k : Nat) (z : Point τ) : Frame τ .key .key
  | later (a : Point τ) : Frame τ .key .key
  | filter (k : Point τ) : Frame τ .maybe .maybe
  | last : Frame τ .tag .maybe
  | probeFirst (h : Heap τ) (u : Window τ) (v : Window τ) (a : Point τ) (b : Point τ) : Frame τ .value .maybe
  | probeSecond (h : Heap τ) (u : Window τ) (v : Window τ) (a : Point τ) (b : Point τ) (i : Value τ) : Frame τ .value .maybe
  | probeHit (h : Heap τ) (v : Window τ) (x : Point τ) (y : Point τ) : Frame τ .maybe .maybe
  | probeValue : Frame τ .value .maybe
  | probeL (h : Heap τ) (v : Window τ) (x : Point τ) (y : Point τ) : Frame τ .value .maybe
  | probeR (h : Heap τ) (v : Window τ) (x : Point τ) (y : Point τ) (i : Value τ) : Frame τ .value .maybe
  | both (h : Heap τ) (u : Window τ) (c : Nat) : Frame τ .key .key
  | joinL (h : Heap τ) (u : Window τ) (v : Window τ) (a : Point τ) (b : Point τ) : Frame τ .value .choice
  | joinR (h : Heap τ) (u : Window τ) (v : Window τ) (a : Point τ) (b : Point τ) (l : Value τ) : Frame τ .value .choice
  | joinX (h : Heap τ) (u : Window τ) (v : Window τ) (a : Point τ) (b : Point τ) (l : Value τ) (r : Value τ) : Frame τ .value .choice
  | joinY (h : Heap τ) (u : Window τ) (v : Window τ) (a : Point τ) (b : Point τ) (l : Value τ) (r : Value τ) (p : Value τ) : Frame τ .value .choice
  | joinHit (h : Heap τ) (u : Window τ) (v : Window τ) (c : Nat) (s : Value τ) (t : Value τ) : Frame τ .maybe .choice
  | splitOn : Frame τ .key .choice
  | changeL (h : Heap τ) (u : Window τ) (v : Window τ) (old : Ptr τ) (y : Point τ) (a : Point τ) (b : Point τ) : Frame τ .tag .choice
  | changeR (h : Heap τ) (u : Window τ) (v : Window τ) (old : Ptr τ) (y : Point τ) (a : Point τ) (b : Point τ) (l : Value τ) : Frame τ .tag .choice
  -- Batching
  | choice (h : Heap τ) (test : Test τ) (n : Nat) (a : Point τ) (b : Point τ) (rest : Commands τ) : Frame τ .choice .batch
  | emitR (h : Heap τ) (test : Test τ) (n : Nat) (a : Point τ) (k : Point τ) : Frame τ .batch .batch
  | emitL (r : Nat) : Frame τ .batch .batch
  | sendR (h : Heap τ) (a : Point τ) (n : Nat) (p : Ptr τ) : Frame τ .batch .batch
  | sendL (r : Nat) (d : Nat) : Frame τ .batch .batch
  | planL (d : Nat) (n : Nat) : Frame τ .median .median
  | planR (k : Point τ) (l : Plan τ) (d : Nat) : Frame τ .median .median
  | planned (h : Heap τ) (s : Sources τ) (copy : Bool) (time : Nat) : Frame τ .median .table
  | compiled (copy : Bool) (time : Nat) (ticks : Nat) : Frame τ .panel .table
  | compile (h : Heap τ) (s : Sources τ) (copy : Bool) : Frame τ .batch .table
  -- Region
  | cons (i : J τ) : Frame τ .jobs .jobs
  | listedL (h : Heap τ) (n : Nat) (p : Ptr τ) : Frame τ .jobs .jobs
  | listedR (xs : Jobs τ) : Frame τ .jobs .jobs
  | partition (i : J τ) (left : Bool) : Frame τ .halves .halves
  | divide (w : Params) (z : Fence τ) (x : Token τ) (l : Tree τ) (r : Tree τ) (h : Heap τ) (s : Base τ) : Frame τ .halves .region
  | madeL (w : Params) (z : Fence τ) (x : Token τ) (r : Tree τ) (ys : Jobs τ) (base : Ptr τ) (s : Base τ) : Frame τ .region .region
  | madeR (w : Params) (z : Fence τ) (x : Token τ) (l : Rgn τ) (base : Ptr τ) (d : Nat) : Frame τ .region .region
  | height (w : Params) (z : Fence τ) (x : Token τ) (h : Heap τ) (l : Rgn τ) (r : Rgn τ) (base : Ptr τ) (d : Nat) : Frame τ .flag .region
  | makeNode (x : Token τ) (l : Rgn τ) (r : Rgn τ) (d : Nat) : Frame τ .table .region
  | newHeight (w : Params) (z : Fence τ) (x : Token τ) (h : Heap τ) (a : Two τ) (base : Ptr τ) (l : Rgn τ) (r : Rgn τ) (y : Point τ) (size : Nat) : Frame τ .flag .revision
  | repaired (x : Token τ) (l : Rgn τ) (r : Rgn τ) (y : Point τ) (size : Nat) : Frame τ .table .revision
  | editL (h : Heap τ) (w : Params) (z : Fence τ) (x : Token τ) (old : Rgn τ) (s : Base τ) (right : Rgn τ) : Frame τ .revision .revision
  | editPoint (w : Params) (z : Fence τ) (x : Token τ) (h : Heap τ) (old : Rgn τ) (s : Base τ) (l : Rgn τ) (r : Rgn τ) (d : Nat) : Frame τ .value .revision
  | editR (w : Params) (z : Fence τ) (x : Token τ) (old : Rgn τ) (s : Base τ) (left : Rgn τ) : Frame τ .revision .revision
  | rebuild (w : Params) (z : Fence τ) (t : Tree τ) (h : Heap τ) (s : Base τ) : Frame τ .jobs .region
  | moveL (x : Token τ) (old : Two τ) (right : Rgn τ) : Frame τ .region .region
  | moveR (x : Token τ) (old : Two τ) (left : Rgn τ) : Frame τ .region .region
  | sweepL (g : Heap τ) (x : Token τ) (r : Tree τ) (old : Two τ) (rest : Rgn τ) (base : Ptr τ) (s : Base τ) : Frame τ .region .region
  | sweepR (g : Heap τ) (x : Token τ) (old : Two τ) (base : Ptr τ) (left : Rgn τ) (d : Nat) : Frame τ .region .region
  -- Frames
  | collected (h : Heap τ) (n : Nat) (p : Ptr τ) : Frame τ .jobs .jobs
  | reframed (w : Params) (path : Path) (t : Tree τ) (rank : Nat) (old : Rgn τ) : Frame τ .stack .stack
  | saved (rank : Nat) (p : Ptr τ) (d : Nat) : Frame τ .region .stack
  | evacuated (g : Heap τ) (t : Tree τ) (rank : Nat) (old : Rgn τ) : Frame τ .stack .stack
  | found (w : Params) (t : Tree τ) (i : J τ) (h : Heap τ) (n : Nat) (p : Ptr τ) (rank : Nat) (old : Rgn τ) : Frame τ .flag .stack
  | popped (w : Params) (t : Tree τ) (i : J τ) (rank : Nat) (old : Rgn τ) : Frame τ .stack .stack
  | updated (rank : Nat) (p : Ptr τ) (d : Nat) : Frame τ .revision .stack
  | carryJobs (w : Params) (t : Tree τ) (h : Heap τ) (r : Nat) (xs : Jobs τ) (n : Nat) (p : Ptr τ) : Frame τ .jobs .stack
  | carryNext (w : Params) (t : Tree τ) (h : Heap τ) (r : Nat) (n : Nat) (p : Ptr τ) : Frame τ .jobs .stack
  -- Host
  | assignL (s : Slots τ) : Frame τ .slots .slots
  | assignR (s : Slots τ) : Frame τ .slots .slots
  | tabulate (w : Params) (i : J τ) : Frame τ .slots .slots
  | bisect (i : J τ) : Frame τ .halves .halves
  | cut (d : Nat) : Frame τ .halves .jobs
  | sortL (d : Nat) (ys : Jobs τ) : Frame τ .jobs .jobs
  | sortR (xs : Jobs τ) : Frame τ .jobs .jobs
  | map (x : Token τ) : Frame τ .tokens .tokens
  | split (x : Token τ) : Frame τ .split .split
  | select (d : Nat) : Frame τ .split .tree
  | selectL (d : Nat) (x : Token τ) (ys : Toks τ) : Frame τ .tree .tree
  | selectR (x : Token τ) (l : Tree τ) : Frame τ .tree .tree
  | flatL (x : Token τ) (r : Tree τ) : Frame τ .tokens .tokens
  | flatR (xs : Toks τ) (x : Token τ) : Frame τ .tokens .tokens
  | inject (x : Token τ) : Frame τ .tokens .tree
  | replaced : Frame τ .tokens .tree
  | inserted : Frame τ .tree .moved
  | insertL (y : Token τ) (r : Tree τ) : Frame τ .moved .moved
  | insertR (y : Token τ) (l : Tree τ) : Frame τ .moved .moved
  | retire (r : Tree τ) : Frame τ .number .number
  | sorted (w : Params) (xs : Jobs τ) : Frame τ .jobs .setup
  | keys (w : Params) (xs : Jobs τ) : Frame τ .tokens .setup
  | spatial (w : Params) (xs : Jobs τ) : Frame τ .tree .setup
  | dictionary (t : Tree τ) : Frame τ .slots .setup
  | insertedAt (w : Params) (t : Tree τ) (s : Slots τ) (i : J τ) : Frame τ .moved .routed
  | retired (w : Params) (s : Slots τ) (i : J τ) (t : Tree τ) (path : Path) : Frame τ .number .routed
  | assigned (t : Tree τ) (path : Path) : Frame τ .slots .routed
  -- Transactions
  | routed (w : Params) (h : Heap τ) (p : Ptr τ) (i : J τ) : Frame τ .routed .operation
  | located (w : Params) (h : Heap τ) (c : Ctl τ) : Frame τ .item .operation
  | removed (w : Params) (t : Tree τ) (h : Heap τ) (p : Ptr τ) (i : J τ) : Frame τ .slots .operation
  | ready (w : Params) (t : Tree τ) (s : Slots τ) (xs : Jobs τ) (path : Path) : Frame τ .stack .operation
  | final (t : Tree τ) (s : Slots τ) (d : Nat) : Frame τ .stack .operation
  | setup (w : Params) (xs : Jobs τ) : Frame τ .setup .operation
  | opened (t : Tree τ) (s : Slots τ) (rank : Nat) : Frame τ .region .operation
  | reset (w : Params) : Frame τ .jobs .operation
  | refresh (t : Tree τ) (s : Slots τ) : Frame τ .stack .operation
  | width : Frame τ .depth .depth
  | report : Frame τ .value .number
  | started (w : Params) (xs : Jobs τ) : Frame τ .depth .finished
  | staged (w : Params) (s : Phys.State τ) (e : Edit τ.T) : Frame τ .depth .finished
  | start : Frame τ .operation .finished
  | settle (w : Params) (age : Nat) (seed : Nat) (delta : Nat) : Frame τ .operation .finished
  | install (age : Nat) (dropped : Nat) (mid : Ctl τ) (retired : Bool) : Frame τ .operation .finished
  | finish (h : Heap τ) (c : Ctl τ) (age : Nat) (seed : Nat) (delta : Nat) (dropped : Nat) (mid : Ctl τ) (retired : Bool) : Frame τ .number .finished

def Frame.buffers {a b : Port} : Frame τ a b → Nat
  | .boundary _ => 0
  | .balanceL _ _ => 0
  | .balanceR _ _ => 0
  | .increase _ => 0
  | .clipJoin _ _ _ => 0
  | .seam _ _ _ _ => 0
  | .cross _ _ _ _ => 0
  | .trimmed _ _ _ => 0
  | .fill _ _ _ _ => 0
  | .dyed _ _ _ _ => 0
  | .coat _ _ _ => 0
  | .coated _ _ _ => 0
  | .sampleMask _ _ _ _ => 0
  | .selected _ _ _ _ _ _ => 0
  | .fuseFull _ _ _ => 0
  | .fuseMask _ _ => 0
  | .sliceFull _ _ _ _ => 0
  | .sliceMask _ _ _ _ _ => 0
  | .sliceBase _ _ _ => 0
  | .halfL _ l r _ => planCells l+planCells r
  | .halfR _ l r _ _ => planCells l+planCells r
  | .assembledL _ r _ _ => planCells r
  | .assembledR _ _ _ => 0
  | .united _ => 0
  | .suffix _ _ _ _ => 0
  | .pick _ => 0
  | .firstHit _ _ _ => 0
  | .isSome  => 0
  | .atPoint _ _ _ => 0
  | .atJob _ => 0
  | .threshold _ _ _ _ => 0
  | .later _ => 0
  | .filter _ => 0
  | .last  => 0
  | .probeFirst _ _ _ _ _ => 0
  | .probeSecond _ _ _ _ _ _ => 0
  | .probeHit _ _ _ _ => 0
  | .probeValue  => 0
  | .probeL _ _ _ _ => 0
  | .probeR _ _ _ _ _ => 0
  | .both _ _ _ => 0
  | .joinL _ _ _ _ _ => 0
  | .joinR _ _ _ _ _ _ => 0
  | .joinX _ _ _ _ _ _ _ => 0
  | .joinY _ _ _ _ _ _ _ _ => 0
  | .joinHit _ _ _ _ _ _ => 0
  | .splitOn  => 0
  | .changeL _ _ _ _ _ _ _ => 0
  | .changeR _ _ _ _ _ _ _ _ => 0
  | .choice _ _ _ _ _ rest => rest.length
  | .emitR _ _ _ _ _ => 0
  | .emitL _ => 0
  | .sendR _ _ _ _ => 0
  | .sendL _ _ => 0
  | .planL _ _ => 0
  | .planR _ l _ => planCells l
  | .planned _ _ _ _ => 0
  | .compiled _ _ _ => 0
  | .compile _ _ _ => 0
  | .cons _ => 0
  | .listedL _ _ _ => 0
  | .listedR xs => xs.length
  | .partition _ _ => 0
  | .divide _ _ _ _ _ _ _ => 0
  | .madeL _ _ _ _ ys _ _ => ys.length
  | .madeR _ _ _ _ _ _ => 0
  | .height _ _ _ _ _ _ _ _ => 0
  | .makeNode _ _ _ _ => 0
  | .newHeight _ _ _ _ _ _ _ _ _ _ => 0
  | .repaired _ _ _ _ _ => 0
  | .editL _ _ _ _ _ _ _ => 0
  | .editPoint _ _ _ _ _ _ _ _ _ => 0
  | .editR _ _ _ _ _ _ => 0
  | .rebuild _ _ _ _ _ => 0
  | .moveL _ _ _ => 0
  | .moveR _ _ _ => 0
  | .sweepL _ _ _ _ _ _ _ => 0
  | .sweepR _ _ _ _ _ _ => 0
  | .collected _ _ _ => 0
  | .reframed _ _ _ _ _ => 0
  | .saved _ _ _ => 0
  | .evacuated _ _ _ _ => 0
  | .found _ _ _ _ _ _ _ _ => 0
  | .popped _ _ _ _ _ => 0
  | .updated _ _ _ => 0
  | .carryJobs _ _ _ _ xs _ _ => xs.length
  | .carryNext _ _ _ _ _ _ => 0
  | .assignL _ => 0
  | .assignR _ => 0
  | .tabulate _ _ => 0
  | .bisect _ => 0
  | .cut _ => 0
  | .sortL _ ys => ys.length
  | .sortR xs => xs.length
  | .map _ => 0
  | .split _ => 0
  | .select _ => 0
  | .selectL _ _ ys => ys.length
  | .selectR _ _ => 0
  | .flatL _ _ => 0
  | .flatR xs _ => xs.length
  | .inject _ => 0
  | .replaced  => 0
  | .inserted  => 0
  | .insertL _ _ => 0
  | .insertR _ _ => 0
  | .retire _ => 0
  | .sorted _ xs => xs.length
  | .keys _ xs => xs.length
  | .spatial _ xs => xs.length
  | .dictionary _ => 0
  | .insertedAt _ _ _ _ => 0
  | .retired _ _ _ _ path => path.length
  | .assigned _ path => path.length
  | .routed _ _ _ _ => 0
  | .located _ _ _ => 0
  | .removed _ _ _ _ _ => 0
  | .ready _ _ _ xs path => xs.length+path.length
  | .final _ _ _ => 0
  | .setup _ xs => xs.length
  | .opened _ _ _ => 0
  | .reset _ => 0
  | .refresh _ _ => 0
  | .width  => 0
  | .report  => 0
  | .started _ xs => xs.length
  | .staged _ _ _ => 0
  | .start  => 0
  | .settle _ _ _ _ => 0
  | .install _ _ _ _ => 0
  | .finish _ _ _ _ _ _ _ _ => 0

attribute [local simp] Frame.buffers

end Engine
end Interval.Live
