module

public import Interval.PhysBuild

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Width
open OrderedKeys (Token Tree Slots finish)
variable {τ : Domain}

namespace Phys

abbrev Fix (τ : Domain) := Op τ (Packet (Region τ × Point τ))

def rejoin (w : Params) (z : Fence τ) (x : Token τ) (h : Heap τ) (old : Region τ)
    (s : Base τ) (l r : Region τ) (y : Point τ) (size : Nat) : Fix τ :=
  let top := tall h l r
  let page := change h w (bound z) (old.view h).table (s.page h)
    (l.view h) (r.view h) y top.value
  let f := parent page.mem x page.value.out l r
  ⟨f.mem,⟨(f.value,y),1+size+page.value.heap⟩,top.code ⋄ page.code⟩

def revising (w : Params) (z : Fence τ) (i : Job τ.T) :
    Tree τ → Heap τ → Region τ → Base τ → Fix τ
  | .empty,h,_,_ => .only h ⟨(.borrow (.empty _),.center i.r),1⟩
  | .node _ x l r,h,u,s =>
    if leftOf x i then
      let a := revising w z i l h (u.left h) (s.left h)
      let y := inspectFace h ((u.right h).view h) a.value.out.2
      let v := rejoin w z x a.mem u s a.value.out.1 (u.right h) y.value.last a.value.heap
      ⟨v.mem,v.value,call (a.code ⋄ y.code ⋄ v.code)⟩
    else
      let b := revising w (some x) i r h (u.right h) (s.right h)
      let v := rejoin w z x b.mem u s (u.left h) b.value.out.1 b.value.out.2 b.value.heap
      ⟨v.mem,v.value,call (b.code ⋄ v.code)⟩

structure Revised (B n : Nat) (t : Tree τ) (h : Heap τ) (q : Fix τ)
    (e : Proc (Revision τ)) : Prop where
  grow : Grows B h q.mem (5*e.value.heap)
  root : RegionRep q.mem q.value.out.1 e.value.out.1
  terminal : q.value.out.2 = e.value.out.2
  center : Center e.value.out.2
  bound : Board n t e.value.out.1
  heap : q.value.heap = e.value.heap
  code : q.code = e.code

variable {B n m k : Nat} {t l r : Tree τ} {h g : Heap τ} {a : Base τ} {s : Spine τ}
  {o u v : Region τ} {old b c : Book τ} {x : Token τ} {y : Point τ}

theorem rejoin_ok (w : Params) (z : Fence τ)
    (start : Grows B h g (5*k)) (lim : n ≤ B) (le : leaves l+leaves r ≤ B)
    (source : RegionRep g o old) (data : Board n (.node m x l r) old)
    (base : BaseRep g a s) (small : Columns (.node m x l r) s)
    (left : RegionRep g u b) (right : RegionRep g v c)
    (L : Board n l b) (R : Board n r c) (key : Center y) :
    Revised B n (.node m x l r) h (rejoin w z x g o a u v y k)
      (Eval.rejoin w z x old s b c y k) := by
  have d := data.view.table
  have e := small.here.main
  rw [leaf_sum] at d e
  have test := tall_eq start.clean.order left right x
  have p := change_ok start.clean le source.view.table d base.page e left.view right.view
    L.view R.view w (bound z) key (Eval.high (combineStarts x b c)).value
  obtain ⟨f,g'⟩ := parent_ok p.grow.clean lim le x p.root p.data
    (left.lift p.grow) (right.lift p.grow) L R
  simp only [rejoin,Eval.rejoin,test]
  exact ⟨((start.add p.grow).add f).le (by dsimp only; omega),g',rfl,key,L.fork R x p.data m,
    by simp only [p.heap],by simp only [p.code]⟩

theorem revising_ok (w : Params) (z : Fence τ) (i : Job τ.T)
    (ok : Clean B h) (lim : n ≤ B) (le : leaves t ≤ B)
    (source : RegionRep h o old) (data : Board n t old)
    (base : BaseRep h a s) (small : Columns t s) :
    Revised B n t h (revising w z i t h o a) (Eval.revising w z i t old s) := by
  induction t generalizing z o old a s with
  | empty =>
    exact ⟨ok.id _,(BaseRep.empty h).borrow,rfl,rfl,Board.reuse (Columns.empty _),rfl,rfl⟩
  | node m x l r il ir =>
    rw [leaf_sum] at le
    simp only [revising,Eval.revising]
    split
    · have p := il z (by omega) source.left data.left base.left small.left
      have key : Center (Eval.inspectFace old.right.top
          (Eval.revising w z i l old.left s.left).value.out.2).value.last := by
        rw [(face_ok _ _).eq]
        exact (data.right.view.read _).center p.center
      have f := rejoin_ok w z p.grow lim le (source.lift p.grow) data
        (base.lift p.grow) small p.root (source.right.lift p.grow) p.bound data.right key
      simp only [p.terminal,p.heap,inspectFace_eq ok.order source.right.view]
      exact ⟨f.grow,f.root,f.terminal,f.center,f.bound,f.heap,by simp only [p.code,f.code]⟩
    · have p := ir (some x) (by omega) source.right data.right base.right small.right
      have f := rejoin_ok w z p.grow lim le (source.lift p.grow) data
        (base.lift p.grow) small (source.left.lift p.grow) p.root data.left p.bound p.center
      simp only [p.terminal,p.heap]
      exact ⟨f.grow,f.root,f.terminal,f.center,f.bound,f.heap,by simp only [p.code,f.code]⟩

end Phys
end Interval.Live
