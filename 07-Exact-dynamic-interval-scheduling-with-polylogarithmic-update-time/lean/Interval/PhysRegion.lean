module

public import Interval.PhysCompile

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Width
open OrderedKeys (Token Tree Slots finish)
variable {τ : Domain}

namespace Phys

structure Base (τ : Domain) where
  tree : Ptr τ
  starts : Ptr τ

structure Region (τ : Domain) where
  main : Base τ
  mask : Ptr τ
  ends : Ptr τ
  bag : Ptr τ

structure BaseRep (h : Heap τ) (p : Base τ) (s : Spine τ) : Prop where
  tree : NamesI h p.tree s.tree
  starts : NamesD h p.starts s.starts

structure RegionRep (h : Heap τ) (q : Region τ) (u : Book τ) : Prop where
  main : BaseRep h q.main u.main
  mask : NamesI h q.mask u.mask
  ends : NamesD h q.ends u.ends
  bag : NamesO h q.bag u.bag

variable {B n : Nat} {h g : Heap τ} {p : Base τ} {s : Spine τ}
  {q : Region τ} {u : Book τ} {a : Ptr τ}

theorem BaseRep.lift (z : BaseRep h p s) (e : Grows B h g n) :
    BaseRep g p s := ⟨e.lift z.tree,e.lift z.starts⟩

theorem RegionRep.lift (z : RegionRep h q u) (e : Grows B h g n) :
    RegionRep g q u := ⟨z.main.lift e,e.lift z.mask,e.lift z.ends,e.lift z.bag⟩

def topPage (h : Heap τ) : Ptr τ → Ptr τ
  | .addr i => (load h (.addr i)).c
  | _ => .flat none

theorem topPage_ok {t : IndexTree τ} (r : NamesI h a t) :
    NamesR h (topPage h a) t.top := by
  cases r with
  | nilI => exact .flat _
  | index e _ _ x => simpa only [topPage,load,e] using x

def Base.empty (τ : Domain) : Base τ := ⟨.nil,.nil⟩

def Base.page (p : Base τ) (h : Heap τ) := topPage h p.tree

theorem BaseRep.page (z : BaseRep h p s) : NamesR h (p.page h) s.top := topPage_ok z.tree

def Region.view (q : Region τ) (h : Heap τ) : Window τ :=
  ⟨⟨topPage h q.mask,q.main.page h⟩,q.main.starts,q.ends⟩

theorem RegionRep.view (z : RegionRep h q u) : WindowRep h (q.view h) u.top :=
  ⟨⟨topPage_ok z.mask,z.main.page⟩,z.main.starts,z.ends⟩

theorem BaseRep.empty (h : Heap τ) : BaseRep h (.empty τ) .empty := ⟨.nilI,.nilL⟩

def Region.borrow (p : Base τ) : Region τ := ⟨p,.nil,.nil,.nil⟩

theorem BaseRep.borrow (z : BaseRep h p s) : RegionRep h (.borrow p) (reuse s) :=
  ⟨z,.nilI,.nilL,.nilO⟩

def Region.single (i : Job τ.T) : Region τ :=
  ⟨⟨.nil,.hit (Point.center i.l).next (.center i.r)⟩,.nil,
    .hit (Point.center i.r).next (.center i.r),.localJob i⟩

theorem RegionRep.single (h : Heap τ) (i : Job τ.T) :
    RegionRep h (.single i) (.single i) :=
  ⟨⟨.nilI,.hit ..⟩,.nilI,.hit ..,.localJob _⟩

theorem index_left {t : IndexTree τ} (r : NamesI h a t) :
    NamesI h (load h a).a t.left := by
  cases r with
  | nilI => exact .nilI
  | index e child _ _ => simpa only [load,e] using child

theorem locator_left {t : Locator τ} (r : NamesD h a t) :
    NamesD h (load h a).a t.left := by
  cases r with
  | nilL | hit => exact .nilL
  | locator e child _ => simpa only [load,e] using child

theorem owner_left {t : Owner τ} (r : NamesO h a t) :
    NamesO h (load h a).a t.left := by
  cases r with
  | nilO | localJob => exact .nilO
  | owner e child _ => simpa only [load,e] using child

def Base.left (p : Base τ) (h : Heap τ) : Base τ :=
  ⟨(load h p.tree).a,(load h p.starts).a⟩

def Region.left (q : Region τ) (h : Heap τ) : Region τ :=
  ⟨q.main.left h,(load h q.mask).a,(load h q.ends).a,(load h q.bag).a⟩

theorem BaseRep.left (z : BaseRep h p s) : BaseRep h (p.left h) s.left :=
  ⟨index_left z.tree,locator_left z.starts⟩

theorem RegionRep.left (z : RegionRep h q u) : RegionRep h (q.left h) u.left :=
  ⟨z.main.left,index_left z.mask,locator_left z.ends,owner_left z.bag⟩

theorem index_right {t : IndexTree τ} (r : NamesI h a t) :
    NamesI h (load h a).b t.right := by
  cases r with
  | nilI => exact .nilI
  | index e _ child _ => simpa only [load,e] using child

theorem locator_right {t : Locator τ} (r : NamesD h a t) :
    NamesD h (load h a).b t.right := by
  cases r with
  | nilL | hit => exact .nilL
  | locator e _ child => simpa only [load,e] using child

theorem owner_right {t : Owner τ} (r : NamesO h a t) :
    NamesO h (load h a).b t.right := by
  cases r with
  | nilO | localJob => exact .nilO
  | owner e _ child => simpa only [load,e] using child

def Base.right (p : Base τ) (h : Heap τ) : Base τ :=
  ⟨(load h p.tree).b,(load h p.starts).b⟩

def Region.right (q : Region τ) (h : Heap τ) : Region τ :=
  ⟨q.main.right h,(load h q.mask).b,(load h q.ends).b,(load h q.bag).b⟩

theorem BaseRep.right (z : BaseRep h p s) : BaseRep h (p.right h) s.right :=
  ⟨index_right z.tree,locator_right z.starts⟩

theorem RegionRep.right (z : RegionRep h q u) : RegionRep h (q.right h) u.right :=
  ⟨z.main.right,index_right z.mask,locator_right z.ends,owner_right z.bag⟩


end Phys
end Interval.Live
