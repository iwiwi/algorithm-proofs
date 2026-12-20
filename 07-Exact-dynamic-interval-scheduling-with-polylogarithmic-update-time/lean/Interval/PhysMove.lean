module

public import Interval.PhysRevise

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Width
open OrderedKeys (Token Tree Slots finish)
variable {τ : Domain}

namespace Phys

def moving (w : Params) (z : Fence τ) :
    Path → Tree τ → Heap τ → Region τ → Base τ → Piece τ
  | [],t,h,u,s =>
    let a := enumerate h (h.length+1) u.bag
    let b := construct w z t h a.value s
    ⟨b.mem,b.value,a.code ⋄ b.code⟩
  | true::a,.node _ x l _,h,u,s =>
    let b := moving w z a l h (u.left h) (s.left h)
    let p := parent b.mem x (u.view h).table b.value.out (u.right h)
    ⟨p.mem,⟨p.value,1+b.value.heap⟩,call b.code⟩
  | false::a,.node _ x _ r,h,u,s =>
    let b := moving w (some x) a r h (u.right h) (s.right h)
    let p := parent b.mem x (u.view h).table (u.left h) b.value.out
    ⟨p.mem,⟨p.value,1+b.value.heap⟩,call b.code⟩
  | _::_,.empty,h,u,_ => .only h ⟨u,1⟩

variable {B n k : Nat} {t t' : Tree τ} {h : Heap τ} {a : Base τ} {s : Spine τ}
  {o : Region τ} {old : Book τ} {path : Path}

theorem moving_ok (w : Params) (z : Fence τ)
    (ok : Clean B h) (lim : n ≤ B) (le : leaves t' ≤ B) (more : leaves t ≤ leaves t')
    (route : Changes t t' path k)
    (source : RegionRep h o old) (data : Board n t old)
    (base : BaseRep h a s) (small : Columns t' s) :
    Built B n t' h (moving w z path t' h o a) (Eval.moving w z path t' old s) := by
  induction route generalizing z o old a s with
  | here t t' =>
    have b := construct_ok w z ok lim le base small data.here.slots
    simp only [moving,Eval.moving,enumerate_eq ok.order source.bag (ample source.bag),
      enumerate_value]
    exact ⟨b.grow,b.root,b.bound,b.heap,by simp only [b.code]⟩
  | @left m m' k x l l' r path _ ih =>
    have table := data.view.table
    rw [leaf_sum] at le table
    simp only [leaf_sum] at more
    have p := ih z (by omega) (by omega)
      source.left data.left base.left small.left
    have q := source.right.lift p.grow
    obtain ⟨f,g⟩ := parent_ok p.grow.clean lim le x (source.view.table.lift p.grow)
      (table.mono more) p.root q p.bound data.right
    simp only [moving,Eval.moving]
    exact ⟨(p.grow.add f).le (by dsimp only; omega),g,
      p.bound.fork data.right x (table.mono more) m',
      by simp only [p.heap],by simp only [p.code]⟩
  | @right m m' k x l r r' path _ ih =>
    have table := data.view.table
    rw [leaf_sum] at le table
    simp only [leaf_sum] at more
    have p := ih (some x) (by omega) (by omega)
      source.right data.right base.right small.right
    have q := source.left.lift p.grow
    obtain ⟨f,g⟩ := parent_ok p.grow.clean lim le x (source.view.table.lift p.grow)
      (table.mono more) q p.root data.left p.bound
    simp only [moving,Eval.moving]
    exact ⟨(p.grow.add f).le (by dsimp only; omega),g,
      data.left.fork p.bound x (table.mono more) m',
      by simp only [p.heap],by simp only [p.code]⟩

end Phys
end Interval.Live
