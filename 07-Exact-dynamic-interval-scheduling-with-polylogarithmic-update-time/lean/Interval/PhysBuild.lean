module

public import Interval.PhysFork

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Width
open OrderedKeys (Token Tree Slots finish)
variable {τ : Domain}

namespace Phys

abbrev Piece (τ : Domain) := Op τ (Packet (Region τ))

def construct (w : Params) (z : Fence τ) :
    Tree τ → Heap τ → Pool τ.T → Base τ → Piece τ
  | _,h,[],s => .only h ⟨.borrow s,1⟩
  | .empty,h,i::_,_ => ⟨h,⟨.single i,1⟩,.hold 1 leaf⟩
  | .node _ x l r,h,i::is,s =>
    let xs := i::is
    let d := partition x xs
    let a := construct w z l h d.value.1 (s.left h)
    let b := construct w (some x) r a.mem d.value.2 (s.right h)
    let top := tall b.mem a.value.out b.value.out
    let v := make b.mem w (bound z) (s.page h)
      (a.value.out.view b.mem) (b.value.out.view b.mem) top.value
    let f := parent v.mem x v.value.out a.value.out b.value.out
    ⟨f.mem,⟨f.value,1+a.value.heap+b.value.heap+v.value.heap⟩,
      call (.hold (2*xs.length) d.code ⋄ .hold d.value.2.length a.code ⋄ b.code ⋄
        top.code ⋄ v.code)⟩

structure Built (B n : Nat) (t : Tree τ) (h : Heap τ) (p : Piece τ)
    (e : Proc (Packet (Book τ))) : Prop where
  grow : Grows B h p.mem (5*e.value.heap)
  root : RegionRep p.mem p.value.out e.value.out
  bound : Board n t e.value.out
  heap : p.value.heap = e.value.heap
  code : p.code = e.code

variable {B n : Nat} {t : Tree τ} {h : Heap τ} {a : Base τ} {s : Spine τ} {xs : Pool τ.T}

theorem construct_ok (w : Params) (z : Fence τ)
    (ok : Clean B h) (lim : n ≤ B) (le : leaves t ≤ B)
    (base : BaseRep h a s) (bound : Columns t s) (keys : Keys n xs) :
    Built B n t h (construct w z t h xs a) (Eval.construct w z t xs s) := by
  induction t generalizing z h a s xs with
  | empty =>
    cases xs with
    | nil => exact ⟨ok.id _,base.borrow,.reuse bound,rfl,rfl⟩
    | cons i is =>
      exact ⟨ok.id _,.single h i,.single (keys i (List.mem_cons_self ..)),rfl,rfl⟩
  | node m x l r il ir =>
    cases xs with
    | nil => exact ⟨ok.id _,base.borrow,.reuse bound,rfl,rfl⟩
    | cons i is =>
      rw [leaf_sum] at le
      have small := bound.here.main
      rw [leaf_sum] at small
      have u := il z ok (by omega) base.left bound.left (keys.lower x)
      have v := ir (some x) u.grow.clean (by omega)
        (base.right.lift u.grow) bound.right (keys.upper x)
      have grow := u.grow.add v.grow
      have left := u.root.lift v.grow
      have test := tall_eq v.grow.clean.order left v.root x
      have y := make_ok v.grow.clean le (grow.lift base.page) small left.view v.root.view
        u.bound.view v.bound.view w (Direct.bound z) (Eval.high
          (combineStarts x (Eval.construct w z l (lower x (i::is)) s.left).value.out
          (Eval.construct w (some x) r (upper x (i::is)) s.right).value.out)).value
      obtain ⟨f,g⟩ := parent_ok y.grow.clean lim le x y.root y.data
        (left.lift y.grow) (v.root.lift y.grow) u.bound v.bound
      simp only [construct,Eval.construct,(partition_ok x (i::is)).eq,test]
      exact ⟨((grow.add y.grow).add f).le (by dsimp only; omega),g,u.bound.fork v.bound x y.data m,
        by simp only [u.heap,v.heap,y.heap],by simp only [u.code,v.code,y.code]⟩

end Phys
end Interval.Live
