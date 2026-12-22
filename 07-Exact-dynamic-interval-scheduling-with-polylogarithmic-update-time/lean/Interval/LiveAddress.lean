module

public import Interval.LiveArena

@[expose] public section

namespace Interval.Live
open Direct
open Direct.Rope
variable {τ : Domain}

namespace RAM

variable {h g : Heap τ} {n : Nat} {l r u v : Rope τ}

def flat (h : Heap τ) (v : Tag τ) : R h (.run v) := ⟨.flat v,.flat v⟩

def branches {ht : Nat} {e s : Tag τ} {k : Point τ} (x : R h (.node ht e s k l r)) :
    R h l × R h r := by
  refine ⟨⟨(load h x.ptr).a,?_⟩,⟨(load h x.ptr).b,?_⟩⟩
  · cases x with
    | mk _ ok => cases ok with
      | rope get L _ => simpa only [load,get] using! L
  · cases x with
    | mk _ ok => cases ok with
      | rope get _ R => simpa only [load,get] using! R

def putR (k : Point τ) (a : R h l) (b : R h r) :
    Run h 1 (fun g => R g (Rope.fork k l r)) :=
  let c : Cell τ := ⟨.rope (max l.height r.height+1) r.edge (pick l.sample r.sample) k,
    {a:=a.ptr,b:=b.ptr}⟩
  let i := Ext.one h c ⟨a.ok.prior,b.ok.prior,trivial,trivial,trivial,trivial⟩
  ⟨_,i,⟨.addr h.length,.rope List.getElem?_concat_length (a.ok.extend i) (b.ok.extend i)⟩⟩

def putI {l r : IndexTree τ} (a : I h l) (b : I h r) (p : R h u) :
    Run h 1 (fun g => I g (.node u l r)) :=
  let c : Cell τ := ⟨.index,{a:=a.ptr,b:=b.ptr,c:=p.ptr}⟩
  let i := Ext.one h c ⟨a.ok.prior,b.ok.prior,p.ok.prior,trivial,trivial,trivial⟩
  ⟨_,i,⟨.addr h.length,.index List.getElem?_concat_length (a.ok.extend i)
    (b.ok.extend i) (p.ok.extend i)⟩⟩

def putD {l r : Locator τ} (k : Point τ) (a : D h l) (b : D h r) :
    Run h 1 (fun g => D g (Locator.fork k l r)) :=
  let c : Cell τ := ⟨.locator (later l.limit r.limit) k,{a:=a.ptr,b:=b.ptr}⟩
  let i := Ext.one h c ⟨a.ok.prior,b.ok.prior,trivial,trivial,trivial,trivial⟩
  ⟨_,i,⟨.addr h.length,.locator List.getElem?_concat_length (a.ok.extend i) (b.ok.extend i)⟩⟩

def putO {l r : Owner τ} (a : O h l) (b : O h r) :
    Run h 1 (fun g => O g (Owner.pair l r)) :=
  let c : Cell τ := ⟨.owner (l.count+r.count),{a:=a.ptr,b:=b.ptr}⟩
  let i := Ext.one h c ⟨a.ok.prior,b.ok.prior,trivial,trivial,trivial,trivial⟩
  ⟨_,i,⟨.addr h.length,.owner List.getElem?_concat_length (a.ok.extend i) (b.ok.extend i)⟩⟩

structure P (h : Heap τ) (s : Spine τ) where
  tree : I h s.tree
  starts : D h s.starts

structure B (h : Heap τ) (b : Book τ) where
  main : P h b.main
  mask : I h b.mask
  ends : D h b.ends
  bag : O h b.bag

structure T (h : Heap τ) (t : Table τ) where
  mask : R h t.mask
  full : R h t.full

structure S (h : Heap τ) (s : Input τ) where
  old : T h s.old
  base : R h s.base

def P.up {s : Spine τ} (p : P h s) (i : Ext h g n) : P g s :=
  ⟨p.tree.up i,p.starts.up i⟩

def B.up {b : Book τ} (p : B h b) (i : Ext h g n) : B g b :=
  ⟨p.main.up i,p.mask.up i,p.ends.up i,p.bag.up i⟩

def T.up {t : Table τ} (p : T h t) (i : Ext h g n) : T g t :=
  ⟨p.mask.up i,p.full.up i⟩

def S.up {s : Input τ} (p : S h s) (i : Ext h g n) : S g s :=
  ⟨p.old.up i,p.base.up i⟩

def putF {b : Frame τ} {s : Frames τ} (v : B h b.patch) (t : F h s) :
    Run h 1 (fun g => F g (b::s)) :=
  let c : Cell τ := ⟨.frame b.rank,{a:=v.main.tree.ptr,b:=v.main.starts.ptr,c:=v.mask.ptr,d:=v.ends.ptr,e:=v.bag.ptr,f:=t.ptr}⟩
  let i := Ext.one h c ⟨v.main.tree.ok.prior,v.main.starts.ok.prior,v.mask.ok.prior,v.ends.ok.prior,v.bag.ok.prior,t.ok.prior⟩
  ⟨_,i,⟨.addr h.length,.frame List.getElem?_concat_length (v.main.tree.ok.extend i)
    (v.main.starts.ok.extend i) (v.mask.ok.extend i) (v.ends.ok.extend i)
    (v.bag.ok.extend i) (t.ok.extend i)⟩⟩

end RAM
end Interval.Live
