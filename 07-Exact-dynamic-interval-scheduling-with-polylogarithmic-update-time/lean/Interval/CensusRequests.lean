module

public import Interval.CensusPayload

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

def reqTags : {a : Port} → Req τ a → List (Field τ)
  | _,.first h _ _ _ => [.bank h]
  | _,.border h _ _ _ => [.bank h]
  | _,.meld h _ _ _ _ => [.bank h]
  | _,.clip h _ _ _ _ => [.bank h]
  | _,.merge h _ _ _ => [.bank h]
  | _,.dye h _ _ _ => [.bank h]
  | _,.spread h _ _ _ _ => [.bank h]
  | _,.mask h _ _ _ => [.bank h]
  | _,.fuse h _ _ _ => [.bank h]
  | _,.slice h _ _ _ => [.bank h]
  | _,.assemble h _ _ => [.bank h]
  | _,.point h _ _ _ => [.bank h]
  | _,.inverse h _ _ _ _ _ => [.bank h]
  | _,.suffix h _ _ _ _ => [.bank h]
  | _,.prefixPart h _ _ _ _ => [.bank h]
  | _,.span h _ _ _ _ => [.bank h]
  | _,.locate h _ _ _ => [.bank h]
  | _,.earlier h _ _ _ _ => [.bank h]
  | _,.tall h _ _ => [.bank h]
  | _,.observe h _ _ _ => [.bank h]
  | _,.seek h _ _ _ => [.bank h]
  | _,.ask h _ _ _ _ _ => [.bank h]
  | _,.probe h _ _ _ _ => [.bank h]
  | _,.both h _ _ _ _ _ => [.bank h]
  | _,.joinTest h _ _ _ _ => [.bank h]
  | _,.changeTest h _ _ _ _ _ _ => [.bank h]
  | _,.emit h _ _ _ _ _ => [.bank h]
  | _,.send h _ _ _ _ => [.bank h]
  | _,.plan _ _ _ => []
  | _,.compile h _ _ _ => [.bank h]
  | _,.repair h _ _ _ _ _ => [.bank h]
  | _,.copy g h _ _ => [.bank g,.bank h]
  | _,.append _ _ => []
  | _,.enumerate h _ _ => [.bank h]
  | _,.partition _ _ => []
  | _,.construct _ _ t h _ _ => [.spatial t,.bank h]
  | _,.rejoin _ _ _ h _ _ _ _ _ _ => [.bank h]
  | _,.revise _ _ _ t h _ _ => [.spatial t,.bank h]
  | _,.move _ _ path t h _ _ => [.path false path,.spatial t,.bank h]
  | _,.sweep g t h _ _ => [.bank g,.spatial t,.bank h]
  | _,.owns h _ t _ => [.bank h,.spatial t]
  | _,.collect h _ _ => [.bank h]
  | _,.reframe _ path t h _ _ => [.path false path,.spatial t,.bank h]
  | _,.evacuate t g h _ _ => [.spatial t,.bank g,.bank h]
  | _,.pop _ t _ h _ _ => [.spatial t,.bank h]
  | _,.push _ t h _ _ _ => [.spatial t,.bank h]
  | _,.carry _ t h _ _ _ _ => [.spatial t,.bank h]
  | _,.lookup s _ _ => [.slots s]
  | _,.assign s _ _ _ => [.slots s]
  | _,.tabulate _ _ => []
  | _,.bisect _ _ => []
  | _,.weave _ _ => []
  | _,.sort _ _ => []
  | _,.map _ => []
  | _,.split _ _ => []
  | _,.select _ _ => []
  | _,.flatten t => [.spatial t]
  | _,.concat _ _ => []
  | _,.inject _ _ => []
  | _,.replace t _ => [.spatial t]
  | _,.insert _ t => [.spatial t]
  | _,.retire t path => [.spatial t,.path false path]
  | _,.setup _ _ => []
  | _,.route _ t s _ => [.spatial t,.slots s]
  | _,.stage _ h s _ => [.bank h,.spatial s.tree,.slots s.slots]
  | _,.build _ _ => []
  | _,.reset _ g u => [.bank g,.spatial u.tree,.slots u.slots]
  | _,.refresh g u => [.bank g,.spatial u.tree,.slots u.slots]
  | _,.width _ _ => []
  | _,.read h _ => [.bank h]
  | _,.init _ _ => []
  | _,.edit _ s _ => [.bank s.mem,.spatial s.ctl.tree,.slots s.ctl.slots]
  | _,.query s => [.bank s.mem,.spatial s.ctl.tree,.slots s.ctl.slots]

theorem req_tags {a : Port} (v : Req τ a) :
    (reqFields v).filter track = reqTags v := by
  rw [code_req]
  cases v with
  | first h n p a =>
    change readout (τ:=τ) ((Format.pair Format.bank (Format.pair Format.count (Format.pair Format.pointer Format.count)))) (h,n,p,a) = [.bank h]
    census_reads
  | border h right n p =>
    change readout (τ:=τ) ((Format.pair Format.bank (Format.pair Format.flag (Format.pair Format.count Format.pointer)))) (h,right,n,p) = [.bank h]
    census_reads
  | meld h k n p q =>
    change readout (τ:=τ) ((Format.pair Format.bank (Format.pair Format.point (Format.pair Format.count (Format.pair Format.pointer Format.pointer))))) (h,k,n,p,q) = [.bank h]
    census_reads
  | clip h right k n p =>
    change readout (τ:=τ) ((Format.pair Format.bank (Format.pair Format.flag (Format.pair Format.point (Format.pair Format.count Format.pointer))))) (h,right,k,n,p) = [.bank h]
    census_reads
  | merge h k p q =>
    change readout (τ:=τ) ((Format.pair Format.bank (Format.pair Format.point (Format.pair Format.pointer Format.pointer)))) (h,k,p,q) = [.bank h]
    census_reads
  | dye h right p v =>
    change readout (τ:=τ) ((Format.pair Format.bank (Format.pair Format.flag (Format.pair Format.two Format.value)))) (h,right,p,v) = [.bank h]
    census_reads
  | spread h k p q v =>
    change readout (τ:=τ) ((Format.pair Format.bank (Format.pair Format.point (Format.pair Format.two (Format.pair Format.two Format.value))))) (h,k,p,q,v) = [.bank h]
    census_reads
  | mask h k p q =>
    change readout (τ:=τ) ((Format.pair Format.bank (Format.pair Format.point (Format.pair Format.two Format.two)))) (h,k,p,q) = [.bank h]
    census_reads
  | fuse h k p q =>
    change readout (τ:=τ) ((Format.pair Format.bank (Format.pair Format.point (Format.pair Format.two Format.two)))) (h,k,p,q) = [.bank h]
    census_reads
  | slice h right k s =>
    change readout (τ:=τ) ((Format.pair Format.bank (Format.pair Format.flag (Format.pair Format.point Format.sources)))) (h,right,k,s) = [.bank h]
    census_reads
  | assemble h m s =>
    change readout (τ:=τ) ((Format.pair Format.bank (Format.pair Format.plan Format.sources))) (h,m,s) = [.bank h]
    census_reads
  | point h x n p =>
    change readout (τ:=τ) ((Format.pair Format.bank (Format.pair Format.point (Format.pair Format.count Format.pointer)))) (h,x,n,p) = [.bank h]
    census_reads
  | inverse h k z n p a =>
    change readout (τ:=τ) ((Format.pair Format.bank (Format.pair Format.count (Format.pair Format.point (Format.pair Format.count (Format.pair Format.pointer Format.point)))))) (h,k,z,n,p,a) = [.bank h]
    census_reads
  | suffix h x n p a =>
    change readout (τ:=τ) ((Format.pair Format.bank (Format.pair Format.point (Format.pair Format.count (Format.pair Format.pointer Format.tag))))) (h,x,n,p,a) = [.bank h]
    census_reads
  | prefixPart h x n p a =>
    change readout (τ:=τ) ((Format.pair Format.bank (Format.pair Format.point (Format.pair Format.count (Format.pair Format.pointer Format.tag))))) (h,x,n,p,a) = [.bank h]
    census_reads
  | span h x y n p =>
    change readout (τ:=τ) ((Format.pair Format.bank (Format.pair Format.point (Format.pair Format.point (Format.pair Format.count Format.pointer))))) (h,x,y,n,p) = [.bank h]
    census_reads
  | locate h x n p =>
    change readout (τ:=τ) ((Format.pair Format.bank (Format.pair Format.point (Format.pair Format.count Format.pointer)))) (h,x,n,p) = [.bank h]
    census_reads
  | earlier h y n p a =>
    change readout (τ:=τ) ((Format.pair Format.bank (Format.pair Format.point (Format.pair Format.count (Format.pair Format.pointer Format.point))))) (h,y,n,p,a) = [.bank h]
    census_reads
  | tall h p q =>
    change readout (τ:=τ) ((Format.pair Format.bank (Format.pair Format.pointer Format.pointer))) (h,p,q) = [.bank h]
    census_reads
  | observe h t s x =>
    change readout (τ:=τ) ((Format.pair Format.bank (Format.pair Format.pointer (Format.pair Format.pointer Format.point)))) (h,t,s,x) = [.bank h]
    census_reads
  | seek h u k z =>
    change readout (τ:=τ) ((Format.pair Format.bank (Format.pair Format.window (Format.pair Format.count Format.point)))) (h,u,k,z) = [.bank h]
    census_reads
  | ask h u a b i j =>
    change readout (τ:=τ) ((Format.pair Format.bank (Format.pair Format.window (Format.pair Format.point (Format.pair Format.point (Format.pair Format.value Format.value)))))) (h,u,a,b,i,j) = [.bank h]
    census_reads
  | probe h u v a b =>
    change readout (τ:=τ) ((Format.pair Format.bank (Format.pair Format.window (Format.pair Format.window (Format.pair Format.point Format.point))))) (h,u,v,a,b) = [.bank h]
    census_reads
  | both h u v c k z =>
    change readout (τ:=τ) ((Format.pair Format.bank (Format.pair Format.window (Format.pair Format.window (Format.pair Format.count (Format.pair Format.count Format.point)))))) (h,u,v,c,k,z) = [.bank h]
    census_reads
  | joinTest h u v a b =>
    change readout (τ:=τ) ((Format.pair Format.bank (Format.pair Format.window (Format.pair Format.window (Format.pair Format.point Format.point))))) (h,u,v,a,b) = [.bank h]
    census_reads
  | changeTest h u v old y a b =>
    change readout (τ:=τ) ((Format.pair Format.bank (Format.pair Format.window (Format.pair Format.window (Format.pair Format.pointer (Format.pair Format.point (Format.pair Format.point Format.point))))))) (h,u,v,old,y,a,b) = [.bank h]
    census_reads
  | emit h test n a b rest =>
    change readout (τ:=τ) ((Format.pair Format.bank (Format.pair Format.test (Format.pair Format.count (Format.pair Format.point (Format.pair Format.point Format.cmds)))))) (h,test,n,a,b,rest) = [.bank h]
    census_reads
  | send h a n p rest =>
    change readout (τ:=τ) ((Format.pair Format.bank (Format.pair Format.point (Format.pair Format.count (Format.pair Format.pointer Format.cmds))))) (h,a,n,p,rest) = [.bank h]
    census_reads
  | plan d n xs =>
    change readout (τ:=τ) ((Format.pair Format.count (Format.pair Format.count Format.cmds))) (d,n,xs) = []
    census_reads
  | compile h s copy xs =>
    change readout (τ:=τ) ((Format.pair Format.bank (Format.pair Format.sources (Format.pair Format.flag Format.batch)))) (h,s,copy,xs) = [.bank h]
    census_reads
  | repair h w x s test yes =>
    change readout (τ:=τ) ((Format.pair Format.bank (Format.pair Format.param (Format.pair Format.point (Format.pair Format.sources (Format.pair Format.test Format.flag)))))) (h,w,x,s,test,yes) = [.bank h]
    census_reads
  | copy g h m base =>
    change readout (τ:=τ) ((Format.pair Format.bank (Format.pair Format.bank (Format.pair Format.two Format.pointer)))) (g,h,m,base) = [.bank g,.bank h]
    census_reads
  | append xs ys =>
    change readout (τ:=τ) ((Format.pair Format.jobs Format.jobs)) (xs,ys) = []
    census_reads
  | enumerate h n p =>
    change readout (τ:=τ) ((Format.pair Format.bank (Format.pair Format.count Format.pointer))) (h,n,p) = [.bank h]
    census_reads
  | partition x xs =>
    change readout (τ:=τ) ((Format.pair Format.token Format.jobs)) (x,xs) = []
    census_reads
  | construct w z t h xs s =>
    change readout (τ:=τ) ((Format.pair Format.param (Format.pair Format.fence (Format.pair Format.tree (Format.pair Format.bank (Format.pair Format.jobs Format.base)))))) (w,z,t,h,xs,s) = [.spatial t,.bank h]
    census_reads
  | rejoin w z x h old s l r y size =>
    change readout (τ:=τ) ((Format.pair Format.param (Format.pair Format.fence (Format.pair Format.token (Format.pair Format.bank (Format.pair Format.region (Format.pair Format.base (Format.pair Format.region (Format.pair Format.region (Format.pair Format.point Format.count)))))))))) (w,z,x,h,old,s,l,r,y,size) = [.bank h]
    census_reads
  | revise w z i t h u s =>
    change readout (τ:=τ) ((Format.pair Format.param (Format.pair Format.fence (Format.pair Format.job (Format.pair Format.tree (Format.pair Format.bank (Format.pair Format.region Format.base))))))) (w,z,i,t,h,u,s) = [.spatial t,.bank h]
    census_reads
  | move w z path t h u s =>
    change readout (τ:=τ) ((Format.pair Format.param (Format.pair Format.fence (Format.pair (Format.path false) (Format.pair Format.tree (Format.pair Format.bank (Format.pair Format.region Format.base))))))) (w,z,path,t,h,u,s) = [.path false path,.spatial t,.bank h]
    census_reads
  | sweep g t h u s =>
    change readout (τ:=τ) ((Format.pair Format.bank (Format.pair Format.tree (Format.pair Format.bank (Format.pair Format.region Format.base))))) (g,t,h,u,s) = [.bank g,.spatial t,.bank h]
    census_reads
  | owns h i t p =>
    change readout (τ:=τ) ((Format.pair Format.bank (Format.pair Format.job (Format.pair Format.tree Format.pointer)))) (h,i,t,p) = [.bank h,.spatial t]
    census_reads
  | collect h n p =>
    change readout (τ:=τ) ((Format.pair Format.bank (Format.pair Format.count Format.pointer))) (h,n,p) = [.bank h]
    census_reads
  | reframe w path t h n p =>
    change readout (τ:=τ) ((Format.pair Format.param (Format.pair (Format.path false) (Format.pair Format.tree (Format.pair Format.bank (Format.pair Format.count Format.pointer)))))) (w,path,t,h,n,p) = [.path false path,.spatial t,.bank h]
    census_reads
  | evacuate t g h n p =>
    change readout (τ:=τ) ((Format.pair Format.tree (Format.pair Format.bank (Format.pair Format.bank (Format.pair Format.count Format.pointer))))) (t,g,h,n,p) = [.spatial t,.bank g,.bank h]
    census_reads
  | pop w t i h n p =>
    change readout (τ:=τ) ((Format.pair Format.param (Format.pair Format.tree (Format.pair Format.job (Format.pair Format.bank (Format.pair Format.count Format.pointer)))))) (w,t,i,h,n,p) = [.spatial t,.bank h]
    census_reads
  | push w t h r xs p =>
    change readout (τ:=τ) ((Format.pair Format.param (Format.pair Format.tree (Format.pair Format.bank (Format.pair Format.count (Format.pair Format.jobs Format.pointer)))))) (w,t,h,r,xs,p) = [.spatial t,.bank h]
    census_reads
  | carry w t h r xs n p =>
    change readout (τ:=τ) ((Format.pair Format.param (Format.pair Format.tree (Format.pair Format.bank (Format.pair Format.count (Format.pair Format.jobs (Format.pair Format.count Format.pointer))))))) (w,t,h,r,xs,n,p) = [.spatial t,.bank h]
    census_reads
  | lookup s d k =>
    change readout (τ:=τ) ((Format.pair Format.dict (Format.pair Format.count Format.count))) (s,d,k) = [.slots s]
    census_reads
  | assign s v d k =>
    change readout (τ:=τ) ((Format.pair Format.dict (Format.pair Format.item (Format.pair Format.count Format.count)))) (s,v,d,k) = [.slots s]
    census_reads
  | tabulate w xs =>
    change readout (τ:=τ) ((Format.pair Format.param Format.jobs)) (w,xs) = []
    census_reads
  | bisect d xs =>
    change readout (τ:=τ) ((Format.pair Format.count Format.jobs)) (d,xs) = []
    census_reads
  | weave xs ys =>
    change readout (τ:=τ) ((Format.pair Format.jobs Format.jobs)) (xs,ys) = []
    census_reads
  | sort d xs =>
    change readout (τ:=τ) ((Format.pair Format.count Format.jobs)) (d,xs) = []
    census_reads
  | map xs =>
    change readout (τ:=τ) (Format.jobs) (xs) = []
    census_reads
  | split d xs =>
    change readout (τ:=τ) ((Format.pair Format.count Format.tokens)) (d,xs) = []
    census_reads
  | select d xs =>
    change readout (τ:=τ) ((Format.pair Format.count Format.tokens)) (d,xs) = []
    census_reads
  | flatten t =>
    change readout (τ:=τ) (Format.tree) (t) = [.spatial t]
    census_reads
  | concat xs ys =>
    change readout (τ:=τ) ((Format.pair Format.tokens Format.tokens)) (xs,ys) = []
    census_reads
  | inject x xs =>
    change readout (τ:=τ) ((Format.pair Format.token Format.tokens)) (x,xs) = []
    census_reads
  | replace t x =>
    change readout (τ:=τ) ((Format.pair Format.tree Format.token)) (t,x) = [.spatial t]
    census_reads
  | insert x t =>
    change readout (τ:=τ) ((Format.pair Format.token Format.tree)) (x,t) = [.spatial t]
    census_reads
  | retire t path =>
    change readout (τ:=τ) ((Format.pair Format.tree (Format.path false))) (t,path) = [.spatial t,.path false path]
    census_reads
  | setup w xs =>
    change readout (τ:=τ) ((Format.pair Format.param Format.jobs)) (w,xs) = []
    census_reads
  | route w t s i =>
    change readout (τ:=τ) ((Format.pair Format.param (Format.pair Format.tree (Format.pair Format.dict Format.job)))) (w,t,s,i) = [.spatial t,.slots s]
    census_reads
  | stage w h s e =>
    change readout (τ:=τ) ((Format.pair Format.param (Format.pair Format.bank (Format.pair Format.ctl Format.edit)))) (w,h,s,e) = [.bank h,.spatial s.tree,.slots s.slots]
    census_reads
  | build w xs =>
    change readout (τ:=τ) ((Format.pair Format.param Format.jobs)) (w,xs) = []
    census_reads
  | reset w g u =>
    change readout (τ:=τ) ((Format.pair Format.param (Format.pair Format.bank Format.ctl))) (w,g,u) = [.bank g,.spatial u.tree,.slots u.slots]
    census_reads
  | refresh g u =>
    change readout (τ:=τ) ((Format.pair Format.bank Format.ctl)) (g,u) = [.bank g,.spatial u.tree,.slots u.slots]
    census_reads
  | width n d =>
    change readout (τ:=τ) ((Format.pair Format.count Format.count)) (n,d) = []
    census_reads
  | read h p =>
    change readout (τ:=τ) ((Format.pair Format.bank Format.pointer)) (h,p) = [.bank h]
    census_reads
  | init w xs =>
    change readout (τ:=τ) ((Format.pair Format.param Format.jobs)) (w,xs) = []
    census_reads
  | edit w s e =>
    change readout (τ:=τ) ((Format.pair Format.param (Format.pair Format.state Format.edit))) (w,s,e) = [.bank s.mem,.spatial s.ctl.tree,.slots s.ctl.slots]
    census_reads
  | query s =>
    change readout (τ:=τ) (Format.state) (s) = [.bank s.mem,.spatial s.ctl.tree,.slots s.ctl.slots]
    census_reads

attribute [local simp] reqTags

end Census
end Engine
end Interval.Live
