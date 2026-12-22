module

public import Interval.LiveAssembly

@[expose] public section

namespace Interval.Live
open Direct
open Direct.Rope
open OrderedKeys (Token Tree)
variable {τ : Domain}

namespace RAM

variable {h : Heap τ} {s : Spine τ} {t : IndexTree τ} {u v : Book τ}
  {w : Table τ} {b : Frame τ} {bs : Frames τ}

def indexL {s : IndexTree τ} (p : I h s) : I h s.left := by
  cases s with
  | empty => exact ⟨.nil,.nilI⟩
  | node =>
    refine ⟨(load h p.ptr).a,?_⟩
    cases p with
    | mk _ ok => cases ok with
      | index get L _ _ => simpa only [load,get] using! L

def indexR {s : IndexTree τ} (p : I h s) : I h s.right := by
  cases s with
  | empty => exact ⟨.nil,.nilI⟩
  | node =>
    refine ⟨(load h p.ptr).b,?_⟩
    cases p with
    | mk _ ok => cases ok with
      | index get _ R _ => simpa only [load,get] using! R

def locatorL {s : Locator τ} (p : D h s) : D h s.left := by
  cases s with
  | blank => exact ⟨.nil,.nilL⟩
  | job => exact ⟨.nil,.nilL⟩
  | node =>
    refine ⟨(load h p.ptr).a,?_⟩
    cases p with
    | mk _ ok => cases ok with
      | locator get L _ => simpa only [load,get] using! L

def locatorR {s : Locator τ} (p : D h s) : D h s.right := by
  cases s with
  | blank => exact ⟨.nil,.nilL⟩
  | job => exact ⟨.nil,.nilL⟩
  | node =>
    refine ⟨(load h p.ptr).b,?_⟩
    cases p with
    | mk _ ok => cases ok with
      | locator get _ R => simpa only [load,get] using! R

def ownerL {s : Owner τ} (p : O h s) : O h s.left := by
  cases s with
  | empty => exact ⟨.nil,.nilO⟩
  | one => exact ⟨.nil,.nilO⟩
  | node =>
    refine ⟨(load h p.ptr).a,?_⟩
    cases p with
    | mk _ ok => cases ok with
      | owner get L _ => simpa only [load,get] using! L

def ownerR {s : Owner τ} (p : O h s) : O h s.right := by
  cases s with
  | empty => exact ⟨.nil,.nilO⟩
  | one => exact ⟨.nil,.nilO⟩
  | node =>
    refine ⟨(load h p.ptr).b,?_⟩
    cases p with
    | mk _ ok => cases ok with
      | owner get _ R => simpa only [load,get] using! R

def indexPage (p : I h t) : R h t.top := by
  cases t with
  | empty => exact flat ..
  | node =>
    refine ⟨(load h p.ptr).c,?_⟩
    cases p with
    | mk _ ok => cases ok with
      | index get _ _ q => simpa only [load,get] using! q

def P.empty (h : Heap τ) : P h .empty := ⟨⟨.nil,.nilI⟩,⟨.nil,.nilL⟩⟩
def P.left (p : P h s) : P h s.left := ⟨indexL p.tree,locatorL p.starts⟩
def P.right (p : P h s) : P h s.right := ⟨indexR p.tree,locatorR p.starts⟩
def P.page (p : P h s) : R h s.top := indexPage p.tree

def B.single (h : Heap τ) (i : Job τ.T) : B h (.single i) :=
  ⟨⟨⟨.nil,.nilI⟩,⟨_,.hit ..⟩⟩,⟨.nil,.nilI⟩,⟨_,.hit ..⟩,⟨_,.localJob i⟩⟩
def B.reusing (p : P h s) : B h (reuse s) :=
  ⟨p,⟨.nil,.nilI⟩,⟨.nil,.nilL⟩,⟨.nil,.nilO⟩⟩
def B.left (p : B h u) : B h u.left :=
  ⟨p.main.left,indexL p.mask,locatorL p.ends,ownerL p.bag⟩
def B.right (p : B h u) : B h u.right :=
  ⟨p.main.right,indexR p.mask,locatorR p.ends,ownerR p.bag⟩
def B.table (p : B h u) : T h u.top.table := ⟨indexPage p.mask,p.main.page⟩

def forking (x : Token τ) (p : T h w) (a : B h u) (b : B h v) :
    Run h 5 (fun g => B g (.fork x w u v)) := by
  let ⟨_,i,t⟩ := putI a.main.tree b.main.tree p.full
  let ⟨_,j,d⟩ := putD (.center x.time) (a.main.starts.up i) (b.main.starts.up i)
  let g := i.add j
  let ⟨_,m,y⟩ := putI (a.mask.up g) (b.mask.up g) (p.mask.up g)
  let f := g.add m
  let ⟨_,l,z⟩ := putD (.center x.time) (a.ends.up f) (b.ends.up f)
  let e := f.add l
  let ⟨_,q,o⟩ := putO (a.bag.up e) (b.bag.up e)
  exact ⟨_,e.add q,⟨⟨t.up (j.add (m.add (l.add q))),d.up (m.add (l.add q))⟩,
    y.up (l.add q),z.up q,o⟩⟩

def unpack (p : F h (b::bs)) : B h b.patch × F h bs := by
  let x := load h p.ptr
  refine ⟨⟨⟨⟨x.a,?_⟩,⟨x.b,?_⟩⟩,⟨x.c,?_⟩,⟨x.d,?_⟩,⟨x.e,?_⟩⟩,⟨x.f,?_⟩⟩
  all_goals
    dsimp only [x]
    cases p with
    | mk _ ok => cases ok with
      | frame get _ _ _ _ _ _ => simp only [load,get]; assumption

def fromStack (p : F h bs) : P h (current bs) := by
  cases bs with
  | nil => exact P.empty h
  | cons => exact (unpack p).1.main

end RAM
end Interval.Live
