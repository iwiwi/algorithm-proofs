module

public import Interval.LivePatches

@[expose] public section

namespace Interval.Live
open Direct
open OrderedKeys (Token Tree)
variable {τ : Domain}


def Locator.left : Locator τ → Locator τ
  | .node _ _ l _ => l
  | _ => .blank

def Locator.right : Locator τ → Locator τ
  | .node _ _ _ r => r
  | _ => .blank

/-- The prefix root shared with the next temporal frame. -/
structure Spine (τ : Domain) where
  tree : IndexTree τ
  starts : Locator τ
deriving Inhabited

def Spine.top (s : Spine τ) := s.tree.top
def Spine.empty : Spine τ := ⟨.empty,.blank⟩
def Spine.left (s : Spine τ) : Spine τ := ⟨s.tree.left,s.starts.left⟩
def Spine.right (s : Spine τ) : Spine τ := ⟨s.tree.right,s.starts.right⟩
def Spine.read (s : Spine τ) := Live.get s.top s.starts

structure Book (τ : Domain) where
  main : Spine τ
  mask : IndexTree τ
  ends : Locator τ
  bag : Owner τ
deriving Inhabited

def Book.top (u : Book τ) : Face τ := ⟨⟨u.mask.top,u.main.top⟩,u.main.starts,u.ends⟩
def Book.left (u : Book τ) : Book τ := ⟨u.main.left,u.mask.left,u.ends.left,u.bag.left⟩
def Book.right (u : Book τ) : Book τ := ⟨u.main.right,u.mask.right,u.ends.right,u.bag.right⟩

def combineStarts (x : Token τ) (l r : Book τ) :=
  Locator.fork (.center x.time) l.top.starts r.top.starts

def Book.fork (x : Token τ) (v : Table τ) (l r : Book τ) : Book τ :=
  ⟨⟨.node v.full l.main.tree r.main.tree,combineStarts x l r⟩,
    .node v.mask l.mask r.mask,Locator.fork (.center x.time) l.ends r.ends,.pair l.bag r.bag⟩

def Book.single (i : Job τ.T) : Book τ :=
  ⟨⟨.empty,Locator.one false i⟩,.empty,Locator.one true i,.one i⟩

def reuse (s : Spine τ) : Book τ := ⟨s,.empty,.blank,.empty⟩

structure At (X : Times τ) (z : Fence τ) (t : Tree τ) (p : Pool τ.T) (s : Spine τ) : Prop where
  page : Page X (explicitMap (image X p)) 0 ((bound z).val X+1) s.top
  starts : Locator.Holds X false (image X p) s.starts
  short : s.starts.depth ≤ t.height

def Index (X : Times τ) (z : Fence τ) : Tree τ → Pool τ.T → Spine τ → Prop
  | .empty, p, s => At X z .empty p s
  | .node m x l r, p, s =>
    At X z (.node m x l r) p s ∧
      Index X z l (lower x p) s.left ∧ Index X (some x) r (upper x p) s.right

noncomputable abbrev phi (X : Times τ) (z : Fence τ) (p : Pool τ.T) (A : List Nat) :=
  Compact.Phi ((bound z).val X) (image X p) A

structure Local (X : Times τ) (z : Fence τ) (t : Tree τ) (p : Pool τ.T) (f : Fresh)
    (u : Book τ) (A : List Nat) : Prop where
  above : ∀ a ∈ A, (bound z).val X ≤ a
  contains : Within (Anchors X f p) A
  data : Sheet X (image X p) f A 0 ((bound z).val X+1) u.top.table
  starts : Locator.Holds X false (image X p) u.top.starts
  ends : Locator.Holds X true (image X (localJobs X f p)) u.top.ends
  short : u.top.starts.depth ≤ t.height ∧ u.top.ends.depth ≤ t.height
  payload : Owner.Fits t (localJobs X f p) u.bag

def Layer (X : Times τ) (z : Fence τ) :
    Tree τ → Pool τ.T → Fresh → Book τ → List Nat → Nat → Prop
  | .empty, p, f, u, A, c => Local X z .empty p f u A ∧ c = phi X z p A
  | .node m x l r, p, f, u, A, c =>
    Local X z (.node m x l r) p f u A ∧
      ∃ L R cl cr, Layer X z l (lower x p) f u.left L cl ∧
        Layer X (some x) r (upper x p) f u.right R cr ∧
        Within (L ++ R) A ∧ c = cl + cr + phi X z p A

variable {X : Times τ} {z : Fence τ} {t l r : Tree τ} {x : Token τ} {m c : Nat}
  {p : Pool τ.T} {f : Fresh} {s : Spine τ} {u : Book τ} {A D E : List Nat}


theorem Local.atRoot (h : Local X z t p f u A) : At X z t p u.main :=
  ⟨h.data.full,h.starts,h.short.1⟩

theorem Local.ready (h : Local X z t p f u A) (reg : Region X z t p) :
    Ready X ((bound z).val X) (image X p) f A u.top := by
  obtain ⟨M,page,labels⟩ := h.data.mask
  have ends := h.ends
  rw [image_batch] at ends
  refine ⟨h.data.full.valid,⟨_,page.valid,fun _ le =>
    labels.ok _ (Nat.zero_le _) (Nat.lt_succ_of_le le)⟩,h.starts,ends,?_,reg.sorted,reg.starts⟩
  intro i hi yes
  apply h.contains.keep
  rw [Anchors,image_batch]
  exact List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨hi,yes⟩,rfl⟩

theorem Local.fast {w : Params} (h : Local X z t p f u A)
    (world : World w X) (ok : (bound z).Ok X) (short : t.height ≤ Direct.height w.w) :
    FastFace w u.top := by
  obtain ⟨_,page,_⟩ := h.data.mask
  exact ⟨⟨Tick.bound world ok h.data.full.valid,Nat.le_trans h.short.1 short⟩,
    Tick.bound world ok page.valid,Nat.le_trans h.short.2 short⟩

theorem At.nil (X : Times τ) (z : Fence τ) (t : Tree τ) :
    At X z t [] .empty :=
  ⟨.run (by omega) trivial (fun _ _ _ => rfl),.nil,Nat.zero_le _⟩

theorem Index.root (e : Index X z t p s) :
    At X z t p s := by
  cases t
  · exact e
  · exact e.1

theorem Index.left (e : Index X z (.node m x l r) p s) :
    Index X z l (lower x p) s.left := e.2.1

theorem Index.right (e : Index X z (.node m x l r) p s) :
    Index X (some x) r (upper x p) s.right := e.2.2

theorem Index.empty (X : Times τ) (z : Fence τ) (t : Tree τ) :
    Index X z t [] .empty := by
  induction t generalizing z with
  | empty => exact At.nil ..
  | node _ _ _ _ il ir => exact ⟨At.nil .., il _, ir _⟩

theorem Layer.here (e : Layer X z t p f u A c) : Local X z t p f u A := by
  cases t <;> exact e.1

theorem Layer.index (e : Layer X z t p f u A c) : Index X z t p u.main := by
  induction t generalizing z p u A c with
  | empty => exact e.here.atRoot
  | node m x l r il ir =>
    have read := e.here.atRoot
    obtain ⟨_, _, _, _, _, le, re, _⟩ := e
    exact ⟨read, il le, ir re⟩


theorem At.read (h : At X z t p s) {y : Point τ} (ok : y.Ok X) (yb : y.val X ≤ (bound z).val X) :
    Direct.Represents X y (s.read y) (scan (image X p) (y.val X)) :=
  Full.get_ok h.page.valid h.starts ok yb

end Interval.Live
