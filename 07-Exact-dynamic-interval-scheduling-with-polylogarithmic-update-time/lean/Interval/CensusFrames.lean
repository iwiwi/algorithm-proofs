module

public import Interval.CensusRequests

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

set_option maxHeartbeats 3000000

def frameTags : {a d : Port} → Frame τ a d → List (Field τ)
  | _,_,.boundary _ => []
  | _,_,.balanceL _ _ => []
  | _,_,.balanceR _ _ => []
  | _,_,.increase _ => []
  | _,_,.clipJoin _ _ _ => []
  | _,_,.seam h _ _ _ => [.bank h]
  | _,_,.cross h _ _ _ => [.bank h]
  | _,_,.trimmed _ _ _ => []
  | _,_,.fill h _ _ _ => [.bank h]
  | _,_,.dyed _ _ _ _ => []
  | _,_,.coat _ _ _ => []
  | _,_,.coated _ _ _ => []
  | _,_,.sampleMask h _ _ _ => [.bank h]
  | _,_,.selected h _ _ _ _ _ => [.bank h]
  | _,_,.fuseFull _ _ _ => []
  | _,_,.fuseMask _ _ => []
  | _,_,.sliceFull _ _ _ _ => []
  | _,_,.sliceMask _ _ _ _ _ => []
  | _,_,.sliceBase _ _ _ => []
  | _,_,.halfL _ _ _ _ => []
  | _,_,.halfR _ _ _ _ _ => []
  | _,_,.assembledL _ _ _ _ => []
  | _,_,.assembledR _ _ _ => []
  | _,_,.united _ => []
  | _,_,.suffix h _ _ _ => [.bank h]
  | _,_,.pick _ => []
  | _,_,.firstHit h _ _ => [.bank h]
  | _,_,.isSome => []
  | _,_,.atPoint h _ _ => [.bank h]
  | _,_,.atJob _ => []
  | _,_,.threshold h _ _ _ => [.bank h]
  | _,_,.later _ => []
  | _,_,.filter _ => []
  | _,_,.last => []
  | _,_,.probeFirst h _ _ _ _ => [.bank h]
  | _,_,.probeSecond h _ _ _ _ _ => [.bank h]
  | _,_,.probeHit h _ _ _ => [.bank h]
  | _,_,.probeValue => []
  | _,_,.probeL h _ _ _ => [.bank h]
  | _,_,.probeR h _ _ _ _ => [.bank h]
  | _,_,.both h _ _ => [.bank h]
  | _,_,.joinL h _ _ _ _ => [.bank h]
  | _,_,.joinR h _ _ _ _ _ => [.bank h]
  | _,_,.joinX h _ _ _ _ _ _ => [.bank h]
  | _,_,.joinY h _ _ _ _ _ _ _ => [.bank h]
  | _,_,.joinHit h _ _ _ _ _ => [.bank h]
  | _,_,.splitOn => []
  | _,_,.changeL h _ _ _ _ _ _ => [.bank h]
  | _,_,.changeR h _ _ _ _ _ _ _ => [.bank h]
  | _,_,.choice h _ _ _ _ _ => [.bank h]
  | _,_,.emitR h _ _ _ _ => [.bank h]
  | _,_,.emitL _ => []
  | _,_,.sendR h _ _ _ => [.bank h]
  | _,_,.sendL _ _ => []
  | _,_,.planL _ _ => []
  | _,_,.planR _ _ _ => []
  | _,_,.planned h _ _ _ => [.bank h]
  | _,_,.compiled _ _ _ => []
  | _,_,.compile h _ _ => [.bank h]
  | _,_,.cons _ => []
  | _,_,.listedL h _ _ => [.bank h]
  | _,_,.listedR _ => []
  | _,_,.partition _ _ => []
  | _,_,.divide _ _ _ l r h _ => [.spatial l,.spatial r,.bank h]
  | _,_,.madeL _ _ _ r _ _ _ => [.spatial r]
  | _,_,.madeR _ _ _ _ _ _ => []
  | _,_,.height _ _ _ h _ _ _ _ => [.bank h]
  | _,_,.makeNode _ _ _ _ => []
  | _,_,.newHeight _ _ _ h _ _ _ _ _ _ => [.bank h]
  | _,_,.repaired _ _ _ _ _ => []
  | _,_,.editL h _ _ _ _ _ _ => [.bank h]
  | _,_,.editPoint _ _ _ h _ _ _ _ _ => [.bank h]
  | _,_,.editR _ _ _ _ _ _ => []
  | _,_,.rebuild _ _ t h _ => [.spatial t,.bank h]
  | _,_,.moveL _ _ _ => []
  | _,_,.moveR _ _ _ => []
  | _,_,.sweepL g _ r _ _ _ _ => [.bank g,.spatial r]
  | _,_,.sweepR g _ _ _ _ _ => [.bank g]
  | _,_,.collected h _ _ => [.bank h]
  | _,_,.reframed _ path t _ _ => [.path false path,.spatial t]
  | _,_,.saved _ _ _ => []
  | _,_,.evacuated g t _ _ => [.bank g,.spatial t]
  | _,_,.found _ t _ h _ _ _ _ => [.spatial t,.bank h]
  | _,_,.popped _ t _ _ _ => [.spatial t]
  | _,_,.updated _ _ _ => []
  | _,_,.carryJobs _ t h _ _ _ _ => [.spatial t,.bank h]
  | _,_,.carryNext _ t h _ _ _ => [.spatial t,.bank h]
  | _,_,.assignL s => [.slots s]
  | _,_,.assignR s => [.slots s]
  | _,_,.tabulate _ _ => []
  | _,_,.bisect _ => []
  | _,_,.cut _ => []
  | _,_,.sortL _ _ => []
  | _,_,.sortR _ => []
  | _,_,.map _ => []
  | _,_,.split _ => []
  | _,_,.select _ => []
  | _,_,.selectL _ _ _ => []
  | _,_,.selectR _ l => [.spatial l]
  | _,_,.flatL _ r => [.spatial r]
  | _,_,.flatR _ _ => []
  | _,_,.inject _ => []
  | _,_,.replaced => []
  | _,_,.inserted => []
  | _,_,.insertL _ r => [.spatial r]
  | _,_,.insertR _ l => [.spatial l]
  | _,_,.retire r => [.spatial r]
  | _,_,.sorted _ _ => []
  | _,_,.keys _ _ => []
  | _,_,.spatial _ _ => []
  | _,_,.dictionary t => [.spatial t]
  | _,_,.insertedAt _ t s _ => [.spatial t,.slots s]
  | _,_,.retired _ s _ t path => [.slots s,.spatial t,.path true path]
  | _,_,.assigned t path => [.spatial t,.path true path]
  | _,_,.routed _ h _ _ => [.bank h]
  | _,_,.located _ h c => [.bank h,.spatial c.tree,.slots c.slots]
  | _,_,.removed _ t h _ _ => [.spatial t,.bank h]
  | _,_,.ready _ t s _ path => [.spatial t,.slots s,.path true path]
  | _,_,.final t s _ => [.spatial t,.slots s]
  | _,_,.setup _ _ => []
  | _,_,.opened t s _ => [.spatial t,.slots s]
  | _,_,.reset _ => []
  | _,_,.refresh t s => [.spatial t,.slots s]
  | _,_,.width => []
  | _,_,.report => []
  | _,_,.started _ _ => []
  | _,_,.staged _ s _ => [.bank s.mem,.spatial s.ctl.tree,.slots s.ctl.slots]
  | _,_,.start => []
  | _,_,.settle _ _ _ _ => []
  | _,_,.install _ _ mid _ => [.spatial mid.tree,.slots mid.slots]
  | _,_,.finish h c _ _ _ _ mid _ => [.bank h,.spatial c.tree,.slots c.slots,.spatial mid.tree,.slots mid.slots]

theorem frame_tags {a d : Port} (v : Frame τ a d) :
    (frameFields v).filter track = frameTags v := by
  rw [code_frame]
  cases v with
  | boundary k =>
    change readout (τ:=τ) (Format.point) (k) = []
    census_reads
  | balanceL k p =>
    change readout (τ:=τ) ((Format.pair Format.point Format.pointer)) (k,p) = []
    census_reads
  | balanceR k p =>
    change readout (τ:=τ) ((Format.pair Format.point Format.pointer)) (k,p) = []
    census_reads
  | increase n =>
    change readout (τ:=τ) (Format.count) (n) = []
    census_reads
  | clipJoin right k p =>
    change readout (τ:=τ) ((Format.pair Format.flag (Format.pair Format.point Format.pointer))) (right,k,p) = []
    census_reads
  | seam h k p q =>
    change readout (τ:=τ) ((Format.pair Format.bank (Format.pair Format.point (Format.pair Format.pointer Format.pointer)))) (h,k,p,q) = [.bank h]
    census_reads
  | cross h p q n =>
    change readout (τ:=τ) ((Format.pair Format.bank (Format.pair Format.pointer (Format.pair Format.pointer Format.count)))) (h,p,q,n) = [.bank h]
    census_reads
  | trimmed k p n =>
    change readout (τ:=τ) ((Format.pair Format.point (Format.pair Format.pointer Format.count))) (k,p,n) = []
    census_reads
  | fill h right p v =>
    change readout (τ:=τ) ((Format.pair Format.bank (Format.pair Format.flag (Format.pair Format.two Format.value)))) (h,right,p,v) = [.bank h]
    census_reads
  | dyed right k v n =>
    change readout (τ:=τ) ((Format.pair Format.flag (Format.pair Format.point (Format.pair Format.value Format.count)))) (right,k,v,n) = []
    census_reads
  | coat k q v =>
    change readout (τ:=τ) ((Format.pair Format.point (Format.pair Format.two Format.value))) (k,q,v) = []
    census_reads
  | coated k p n =>
    change readout (τ:=τ) ((Format.pair Format.point (Format.pair Format.pointer Format.count))) (k,p,n) = []
    census_reads
  | sampleMask h k p q =>
    change readout (τ:=τ) ((Format.pair Format.bank (Format.pair Format.point (Format.pair Format.two Format.two)))) (h,k,p,q) = [.bank h]
    census_reads
  | selected h k p q a n =>
    change readout (τ:=τ) ((Format.pair Format.bank (Format.pair Format.point (Format.pair Format.two (Format.pair Format.two (Format.pair Format.tag Format.count)))))) (h,k,p,q,a,n) = [.bank h]
    census_reads
  | fuseFull k p q =>
    change readout (τ:=τ) ((Format.pair Format.point (Format.pair Format.two Format.two))) (k,p,q) = []
    census_reads
  | fuseMask full n =>
    change readout (τ:=τ) ((Format.pair Format.pointer Format.count)) (full,n) = []
    census_reads
  | sliceFull right k mask base =>
    change readout (τ:=τ) ((Format.pair Format.flag (Format.pair Format.point (Format.pair Format.pointer Format.pointer)))) (right,k,mask,base) = []
    census_reads
  | sliceMask right k full base n =>
    change readout (τ:=τ) ((Format.pair Format.flag (Format.pair Format.point (Format.pair Format.pointer (Format.pair Format.pointer Format.count))))) (right,k,full,base,n) = []
    census_reads
  | sliceBase mask full n =>
    change readout (τ:=τ) ((Format.pair Format.pointer (Format.pair Format.pointer Format.count))) (mask,full,n) = []
    census_reads
  | halfL k l r s =>
    change readout (τ:=τ) ((Format.pair Format.point (Format.pair Format.plan (Format.pair Format.plan Format.sources)))) (k,l,r,s) = []
    census_reads
  | halfR k l r left n =>
    change readout (τ:=τ) ((Format.pair Format.point (Format.pair Format.plan (Format.pair Format.plan (Format.pair Format.sources Format.count))))) (k,l,r,left,n) = []
    census_reads
  | assembledL k r other n =>
    change readout (τ:=τ) ((Format.pair Format.point (Format.pair Format.plan (Format.pair Format.sources Format.count)))) (k,r,other,n) = []
    census_reads
  | assembledR k left n =>
    change readout (τ:=τ) ((Format.pair Format.point (Format.pair Format.two Format.count))) (k,left,n) = []
    census_reads
  | united n =>
    change readout (τ:=τ) (Format.count) (n) = []
    census_reads
  | suffix h y n p =>
    change readout (τ:=τ) ((Format.pair Format.bank (Format.pair Format.point (Format.pair Format.count Format.pointer)))) (h,y,n,p) = [.bank h]
    census_reads
  | pick v =>
    change readout (τ:=τ) (Format.tag) (v) = []
    census_reads
  | firstHit h p q =>
    change readout (τ:=τ) ((Format.pair Format.bank (Format.pair Format.pointer Format.pointer))) (h,p,q) = [.bank h]
    census_reads
  | isSome =>
    change readout (τ:=τ) (Format.nil) () = []
    census_reads
  | atPoint h s x =>
    change readout (τ:=τ) ((Format.pair Format.bank (Format.pair Format.pointer Format.point))) (h,s,x) = [.bank h]
    census_reads
  | atJob x =>
    change readout (τ:=τ) (Format.point) (x) = []
    census_reads
  | threshold h s k z =>
    change readout (τ:=τ) ((Format.pair Format.bank (Format.pair Format.pointer (Format.pair Format.count Format.point)))) (h,s,k,z) = [.bank h]
    census_reads
  | later a =>
    change readout (τ:=τ) (Format.point) (a) = []
    census_reads
  | filter k =>
    change readout (τ:=τ) (Format.point) (k) = []
    census_reads
  | last =>
    change readout (τ:=τ) (Format.nil) () = []
    census_reads
  | probeFirst h u v a b =>
    change readout (τ:=τ) ((Format.pair Format.bank (Format.pair Format.window (Format.pair Format.window (Format.pair Format.point Format.point))))) (h,u,v,a,b) = [.bank h]
    census_reads
  | probeSecond h u v a b i =>
    change readout (τ:=τ) ((Format.pair Format.bank (Format.pair Format.window (Format.pair Format.window (Format.pair Format.point (Format.pair Format.point Format.value)))))) (h,u,v,a,b,i) = [.bank h]
    census_reads
  | probeHit h v x y =>
    change readout (τ:=τ) ((Format.pair Format.bank (Format.pair Format.window (Format.pair Format.point Format.point)))) (h,v,x,y) = [.bank h]
    census_reads
  | probeValue =>
    change readout (τ:=τ) (Format.nil) () = []
    census_reads
  | probeL h v x y =>
    change readout (τ:=τ) ((Format.pair Format.bank (Format.pair Format.window (Format.pair Format.point Format.point)))) (h,v,x,y) = [.bank h]
    census_reads
  | probeR h v x y i =>
    change readout (τ:=τ) ((Format.pair Format.bank (Format.pair Format.window (Format.pair Format.point (Format.pair Format.point Format.value))))) (h,v,x,y,i) = [.bank h]
    census_reads
  | both h u c =>
    change readout (τ:=τ) ((Format.pair Format.bank (Format.pair Format.window Format.count))) (h,u,c) = [.bank h]
    census_reads
  | joinL h u v a b =>
    change readout (τ:=τ) ((Format.pair Format.bank (Format.pair Format.window (Format.pair Format.window (Format.pair Format.point Format.point))))) (h,u,v,a,b) = [.bank h]
    census_reads
  | joinR h u v a b l =>
    change readout (τ:=τ) ((Format.pair Format.bank (Format.pair Format.window (Format.pair Format.window (Format.pair Format.point (Format.pair Format.point Format.value)))))) (h,u,v,a,b,l) = [.bank h]
    census_reads
  | joinX h u v a b l r =>
    change readout (τ:=τ) ((Format.pair Format.bank (Format.pair Format.window (Format.pair Format.window (Format.pair Format.point (Format.pair Format.point (Format.pair Format.value Format.value))))))) (h,u,v,a,b,l,r) = [.bank h]
    census_reads
  | joinY h u v a b l r p =>
    change readout (τ:=τ) ((Format.pair Format.bank (Format.pair Format.window (Format.pair Format.window (Format.pair Format.point (Format.pair Format.point (Format.pair Format.value (Format.pair Format.value Format.value)))))))) (h,u,v,a,b,l,r,p) = [.bank h]
    census_reads
  | joinHit h u v c s t =>
    change readout (τ:=τ) ((Format.pair Format.bank (Format.pair Format.window (Format.pair Format.window (Format.pair Format.count (Format.pair Format.value Format.value)))))) (h,u,v,c,s,t) = [.bank h]
    census_reads
  | splitOn =>
    change readout (τ:=τ) (Format.nil) () = []
    census_reads
  | changeL h u v old y a b =>
    change readout (τ:=τ) ((Format.pair Format.bank (Format.pair Format.window (Format.pair Format.window (Format.pair Format.pointer (Format.pair Format.point (Format.pair Format.point Format.point))))))) (h,u,v,old,y,a,b) = [.bank h]
    census_reads
  | changeR h u v old y a b l =>
    change readout (τ:=τ) ((Format.pair Format.bank (Format.pair Format.window (Format.pair Format.window (Format.pair Format.pointer (Format.pair Format.point (Format.pair Format.point (Format.pair Format.point Format.value)))))))) (h,u,v,old,y,a,b,l) = [.bank h]
    census_reads
  | choice h test n a b rest =>
    change readout (τ:=τ) ((Format.pair Format.bank (Format.pair Format.test (Format.pair Format.count (Format.pair Format.point (Format.pair Format.point Format.cmds)))))) (h,test,n,a,b,rest) = [.bank h]
    census_reads
  | emitR h test n a k =>
    change readout (τ:=τ) ((Format.pair Format.bank (Format.pair Format.test (Format.pair Format.count (Format.pair Format.point Format.point))))) (h,test,n,a,k) = [.bank h]
    census_reads
  | emitL r =>
    change readout (τ:=τ) (Format.count) (r) = []
    census_reads
  | sendR h a n p =>
    change readout (τ:=τ) ((Format.pair Format.bank (Format.pair Format.point (Format.pair Format.count Format.pointer)))) (h,a,n,p) = [.bank h]
    census_reads
  | sendL r d =>
    change readout (τ:=τ) ((Format.pair Format.count Format.count)) (r,d) = []
    census_reads
  | planL d n =>
    change readout (τ:=τ) ((Format.pair Format.count Format.count)) (d,n) = []
    census_reads
  | planR k l d =>
    change readout (τ:=τ) ((Format.pair Format.point (Format.pair Format.plan Format.count))) (k,l,d) = []
    census_reads
  | planned h s copy time =>
    change readout (τ:=τ) ((Format.pair Format.bank (Format.pair Format.sources (Format.pair Format.flag Format.count)))) (h,s,copy,time) = [.bank h]
    census_reads
  | compiled copy time ticks =>
    change readout (τ:=τ) ((Format.pair Format.flag (Format.pair Format.count Format.count))) (copy,time,ticks) = []
    census_reads
  | compile h s copy =>
    change readout (τ:=τ) ((Format.pair Format.bank (Format.pair Format.sources Format.flag))) (h,s,copy) = [.bank h]
    census_reads
  | cons i =>
    change readout (τ:=τ) (Format.job) (i) = []
    census_reads
  | listedL h n p =>
    change readout (τ:=τ) ((Format.pair Format.bank (Format.pair Format.count Format.pointer))) (h,n,p) = [.bank h]
    census_reads
  | listedR xs =>
    change readout (τ:=τ) (Format.jobs) (xs) = []
    census_reads
  | partition i left =>
    change readout (τ:=τ) ((Format.pair Format.job Format.flag)) (i,left) = []
    census_reads
  | divide w z x l r h s =>
    change readout (τ:=τ) ((Format.pair Format.param (Format.pair Format.fence (Format.pair Format.token (Format.pair Format.tree (Format.pair Format.tree (Format.pair Format.bank Format.base))))))) (w,z,x,l,r,h,s) = [.spatial l,.spatial r,.bank h]
    census_reads
  | madeL w z x r ys base s =>
    change readout (τ:=τ) ((Format.pair Format.param (Format.pair Format.fence (Format.pair Format.token (Format.pair Format.tree (Format.pair Format.jobs (Format.pair Format.pointer Format.base))))))) (w,z,x,r,ys,base,s) = [.spatial r]
    census_reads
  | madeR w z x l base d =>
    change readout (τ:=τ) ((Format.pair Format.param (Format.pair Format.fence (Format.pair Format.token (Format.pair Format.region (Format.pair Format.pointer Format.count)))))) (w,z,x,l,base,d) = []
    census_reads
  | height w z x h l r base d =>
    change readout (τ:=τ) ((Format.pair Format.param (Format.pair Format.fence (Format.pair Format.token (Format.pair Format.bank (Format.pair Format.region (Format.pair Format.region (Format.pair Format.pointer Format.count)))))))) (w,z,x,h,l,r,base,d) = [.bank h]
    census_reads
  | makeNode x l r d =>
    change readout (τ:=τ) ((Format.pair Format.token (Format.pair Format.region (Format.pair Format.region Format.count)))) (x,l,r,d) = []
    census_reads
  | newHeight w z x h a base l r y size =>
    change readout (τ:=τ) ((Format.pair Format.param (Format.pair Format.fence (Format.pair Format.token (Format.pair Format.bank (Format.pair Format.two (Format.pair Format.pointer (Format.pair Format.region (Format.pair Format.region (Format.pair Format.point Format.count)))))))))) (w,z,x,h,a,base,l,r,y,size) = [.bank h]
    census_reads
  | repaired x l r y size =>
    change readout (τ:=τ) ((Format.pair Format.token (Format.pair Format.region (Format.pair Format.region (Format.pair Format.point Format.count))))) (x,l,r,y,size) = []
    census_reads
  | editL h w z x old s right =>
    change readout (τ:=τ) ((Format.pair Format.bank (Format.pair Format.param (Format.pair Format.fence (Format.pair Format.token (Format.pair Format.region (Format.pair Format.base Format.region))))))) (h,w,z,x,old,s,right) = [.bank h]
    census_reads
  | editPoint w z x h old s l r d =>
    change readout (τ:=τ) ((Format.pair Format.param (Format.pair Format.fence (Format.pair Format.token (Format.pair Format.bank (Format.pair Format.region (Format.pair Format.base (Format.pair Format.region (Format.pair Format.region Format.count))))))))) (w,z,x,h,old,s,l,r,d) = [.bank h]
    census_reads
  | editR w z x old s left =>
    change readout (τ:=τ) ((Format.pair Format.param (Format.pair Format.fence (Format.pair Format.token (Format.pair Format.region (Format.pair Format.base Format.region)))))) (w,z,x,old,s,left) = []
    census_reads
  | rebuild w z t h s =>
    change readout (τ:=τ) ((Format.pair Format.param (Format.pair Format.fence (Format.pair Format.tree (Format.pair Format.bank Format.base))))) (w,z,t,h,s) = [.spatial t,.bank h]
    census_reads
  | moveL x old right =>
    change readout (τ:=τ) ((Format.pair Format.token (Format.pair Format.two Format.region))) (x,old,right) = []
    census_reads
  | moveR x old left =>
    change readout (τ:=τ) ((Format.pair Format.token (Format.pair Format.two Format.region))) (x,old,left) = []
    census_reads
  | sweepL g x r old rest base s =>
    change readout (τ:=τ) ((Format.pair Format.bank (Format.pair Format.token (Format.pair Format.tree (Format.pair Format.two (Format.pair Format.region (Format.pair Format.pointer Format.base))))))) (g,x,r,old,rest,base,s) = [.bank g,.spatial r]
    census_reads
  | sweepR g x old base left d =>
    change readout (τ:=τ) ((Format.pair Format.bank (Format.pair Format.token (Format.pair Format.two (Format.pair Format.pointer (Format.pair Format.region Format.count)))))) (g,x,old,base,left,d) = [.bank g]
    census_reads
  | collected h n p =>
    change readout (τ:=τ) ((Format.pair Format.bank (Format.pair Format.count Format.pointer))) (h,n,p) = [.bank h]
    census_reads
  | reframed w path t rank old =>
    change readout (τ:=τ) ((Format.pair Format.param (Format.pair (Format.path false) (Format.pair Format.tree (Format.pair Format.count Format.region))))) (w,path,t,rank,old) = [.path false path,.spatial t]
    census_reads
  | saved rank p d =>
    change readout (τ:=τ) ((Format.pair Format.count (Format.pair Format.pointer Format.count))) (rank,p,d) = []
    census_reads
  | evacuated g t rank old =>
    change readout (τ:=τ) ((Format.pair Format.bank (Format.pair Format.tree (Format.pair Format.count Format.region)))) (g,t,rank,old) = [.bank g,.spatial t]
    census_reads
  | found w t i h n p rank old =>
    change readout (τ:=τ) ((Format.pair Format.param (Format.pair Format.tree (Format.pair Format.job (Format.pair Format.bank (Format.pair Format.count (Format.pair Format.pointer (Format.pair Format.count Format.region)))))))) (w,t,i,h,n,p,rank,old) = [.spatial t,.bank h]
    census_reads
  | popped w t i rank old =>
    change readout (τ:=τ) ((Format.pair Format.param (Format.pair Format.tree (Format.pair Format.job (Format.pair Format.count Format.region))))) (w,t,i,rank,old) = [.spatial t]
    census_reads
  | updated rank p d =>
    change readout (τ:=τ) ((Format.pair Format.count (Format.pair Format.pointer Format.count))) (rank,p,d) = []
    census_reads
  | carryJobs w t h r xs n p =>
    change readout (τ:=τ) ((Format.pair Format.param (Format.pair Format.tree (Format.pair Format.bank (Format.pair Format.count (Format.pair Format.jobs (Format.pair Format.count Format.pointer))))))) (w,t,h,r,xs,n,p) = [.spatial t,.bank h]
    census_reads
  | carryNext w t h r n p =>
    change readout (τ:=τ) ((Format.pair Format.param (Format.pair Format.tree (Format.pair Format.bank (Format.pair Format.count (Format.pair Format.count Format.pointer)))))) (w,t,h,r,n,p) = [.spatial t,.bank h]
    census_reads
  | assignL s =>
    change readout (τ:=τ) (Format.dict) (s) = [.slots s]
    census_reads
  | assignR s =>
    change readout (τ:=τ) (Format.dict) (s) = [.slots s]
    census_reads
  | tabulate w i =>
    change readout (τ:=τ) ((Format.pair Format.param Format.job)) (w,i) = []
    census_reads
  | bisect i =>
    change readout (τ:=τ) (Format.job) (i) = []
    census_reads
  | cut d =>
    change readout (τ:=τ) (Format.count) (d) = []
    census_reads
  | sortL d ys =>
    change readout (τ:=τ) ((Format.pair Format.count Format.jobs)) (d,ys) = []
    census_reads
  | sortR xs =>
    change readout (τ:=τ) (Format.jobs) (xs) = []
    census_reads
  | map x =>
    change readout (τ:=τ) (Format.token) (x) = []
    census_reads
  | split x =>
    change readout (τ:=τ) (Format.token) (x) = []
    census_reads
  | select d =>
    change readout (τ:=τ) (Format.count) (d) = []
    census_reads
  | selectL d x ys =>
    change readout (τ:=τ) ((Format.pair Format.count (Format.pair Format.token Format.tokens))) (d,x,ys) = []
    census_reads
  | selectR x l =>
    change readout (τ:=τ) ((Format.pair Format.token Format.tree)) (x,l) = [.spatial l]
    census_reads
  | flatL x r =>
    change readout (τ:=τ) ((Format.pair Format.token Format.tree)) (x,r) = [.spatial r]
    census_reads
  | flatR xs x =>
    change readout (τ:=τ) ((Format.pair Format.tokens Format.token)) (xs,x) = []
    census_reads
  | inject x =>
    change readout (τ:=τ) (Format.token) (x) = []
    census_reads
  | replaced =>
    change readout (τ:=τ) (Format.nil) () = []
    census_reads
  | inserted =>
    change readout (τ:=τ) (Format.nil) () = []
    census_reads
  | insertL y r =>
    change readout (τ:=τ) ((Format.pair Format.token Format.tree)) (y,r) = [.spatial r]
    census_reads
  | insertR y l =>
    change readout (τ:=τ) ((Format.pair Format.token Format.tree)) (y,l) = [.spatial l]
    census_reads
  | retire r =>
    change readout (τ:=τ) (Format.tree) (r) = [.spatial r]
    census_reads
  | sorted w xs =>
    change readout (τ:=τ) ((Format.pair Format.param Format.jobs)) (w,xs) = []
    census_reads
  | keys w xs =>
    change readout (τ:=τ) ((Format.pair Format.param Format.jobs)) (w,xs) = []
    census_reads
  | spatial w xs =>
    change readout (τ:=τ) ((Format.pair Format.param Format.jobs)) (w,xs) = []
    census_reads
  | dictionary t =>
    change readout (τ:=τ) (Format.tree) (t) = [.spatial t]
    census_reads
  | insertedAt w t s i =>
    change readout (τ:=τ) ((Format.pair Format.param (Format.pair Format.tree (Format.pair Format.dict Format.job)))) (w,t,s,i) = [.spatial t,.slots s]
    census_reads
  | retired w s i t path =>
    change readout (τ:=τ) ((Format.pair Format.param (Format.pair Format.dict (Format.pair Format.job (Format.pair Format.tree (Format.path true)))))) (w,s,i,t,path) = [.slots s,.spatial t,.path true path]
    census_reads
  | assigned t path =>
    change readout (τ:=τ) ((Format.pair Format.tree (Format.path true))) (t,path) = [.spatial t,.path true path]
    census_reads
  | routed w h p i =>
    change readout (τ:=τ) ((Format.pair Format.param (Format.pair Format.bank (Format.pair Format.pointer Format.job)))) (w,h,p,i) = [.bank h]
    census_reads
  | located w h c =>
    change readout (τ:=τ) ((Format.pair Format.param (Format.pair Format.bank Format.ctl))) (w,h,c) = [.bank h,.spatial c.tree,.slots c.slots]
    census_reads
  | removed w t h p i =>
    change readout (τ:=τ) ((Format.pair Format.param (Format.pair Format.tree (Format.pair Format.bank (Format.pair Format.pointer Format.job))))) (w,t,h,p,i) = [.spatial t,.bank h]
    census_reads
  | ready w t s xs path =>
    change readout (τ:=τ) ((Format.pair Format.param (Format.pair Format.tree (Format.pair Format.dict (Format.pair Format.jobs (Format.path true)))))) (w,t,s,xs,path) = [.spatial t,.slots s,.path true path]
    census_reads
  | final t s d =>
    change readout (τ:=τ) ((Format.pair Format.tree (Format.pair Format.dict Format.count))) (t,s,d) = [.spatial t,.slots s]
    census_reads
  | setup w xs =>
    change readout (τ:=τ) ((Format.pair Format.param Format.jobs)) (w,xs) = []
    census_reads
  | opened t s rank =>
    change readout (τ:=τ) ((Format.pair Format.tree (Format.pair Format.dict Format.count))) (t,s,rank) = [.spatial t,.slots s]
    census_reads
  | reset w =>
    change readout (τ:=τ) (Format.param) (w) = []
    census_reads
  | refresh t s =>
    change readout (τ:=τ) ((Format.pair Format.tree Format.dict)) (t,s) = [.spatial t,.slots s]
    census_reads
  | width =>
    change readout (τ:=τ) (Format.nil) () = []
    census_reads
  | report =>
    change readout (τ:=τ) (Format.nil) () = []
    census_reads
  | started w xs =>
    change readout (τ:=τ) ((Format.pair Format.param Format.jobs)) (w,xs) = []
    census_reads
  | staged w s e =>
    change readout (τ:=τ) ((Format.pair Format.param (Format.pair Format.state Format.edit))) (w,s,e) = [.bank s.mem,.spatial s.ctl.tree,.slots s.ctl.slots]
    census_reads
  | start =>
    change readout (τ:=τ) (Format.nil) () = []
    census_reads
  | settle w age seed delta =>
    change readout (τ:=τ) ((Format.pair Format.param (Format.pair Format.count (Format.pair Format.count Format.count)))) (w,age,seed,delta) = []
    census_reads
  | install age dropped mid retired =>
    change readout (τ:=τ) ((Format.pair Format.count (Format.pair Format.count (Format.pair Format.ctl Format.flag)))) (age,dropped,mid,retired) = [.spatial mid.tree,.slots mid.slots]
    census_reads
  | finish h c age seed delta dropped mid retired =>
    change readout (τ:=τ) ((Format.pair Format.bank (Format.pair Format.ctl (Format.pair Format.count (Format.pair Format.count (Format.pair Format.count (Format.pair Format.count (Format.pair Format.ctl Format.flag)))))))) (h,c,age,seed,delta,dropped,mid,retired) = [.bank h,.spatial c.tree,.slots c.slots,.spatial mid.tree,.slots mid.slots]
    census_reads

attribute [local simp] frameTags

end Census
end Engine
end Interval.Live
