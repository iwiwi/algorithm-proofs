module

public import Interval.ReviseTicks

@[expose] public section

namespace Interval.Direct.Meter
open OrderedKeys (Tree Token)
variable {τ : Domain}

theorem pair_le (w : Params) (v : Nat) : 2*v ≤ tariff w*v := by
  apply Nat.mul_le_mul_right; unfold tariff line; omega

def relocate (w : Params) (z : Fence τ) :
    Path → Tree τ → Book τ → IndexTree τ → Costed (Built τ)
  | [], t, u, s =>
    let b := build w z t u.bag.jobs s
    ⟨⟨b.value.patch,u.bag.cost + b.value.work⟩,2*u.bag.cost+b.ticks⟩
  | true :: a, .node _ _ l _, u, s =>
    let b := relocate w z a l u.left s.left
    ⟨⟨.fork u.top b.value.patch u.right,1+b.value.work⟩,1+b.ticks⟩
  | false :: a, .node _ x _ r, u, s =>
    let b := relocate w (some x) a r u.right s.right
    ⟨⟨.fork u.top u.left b.value.patch,1+b.value.work⟩,1+b.ticks⟩
  | _ :: _, .empty, u, _ => ⟨⟨u,1⟩,1⟩

def reframe (w : Params) (a : Path) (t' : Tree τ) : Frames τ → Costed (Update τ)
  | [] => ⟨⟨[],1⟩,1⟩
  | b :: bs =>
    let tail := reframe w a t' bs
    let z := relocate w none a t' b.patch (current tail.value.frames)
    ⟨⟨⟨b.rank,z.value.patch⟩ :: tail.value.frames,1+z.value.work+tail.value.work⟩,
     1+z.ticks+tail.ticks⟩

variable {X : Times τ} {w : Params} {z : Fence τ} {a : Path}
  {t t' : Tree τ} {p : Pool τ.T} {f : Fresh} {A : List Nat}
  {k age c : Nat} {u : Book τ} {s : IndexTree τ} {fs : Frames τ}

theorem relocate_ok (world : World w X) (plan : Changes t t' a k)
    (before : Region X z t p) (after : Region X z t' p)
    (old : Layer X z t p f u A c) (base : Index X z t' (older X f p) s) :
    let b := Direct.relocate w z a t' u s
    Accounts w b b.work (relocate w z a t' u s) := by
  have unit := tariff_pos w
  induction plan generalizing z p u s A c with
  | here t t' =>
    have contents := old.here.payload.items (before.order.filter _)
    obtain ⟨eq,pay⟩ := build_ok world after base (List.Perm.of_eq contents)
    simp only [Accounts,relocate,Direct.relocate,eq,true_and,Nat.mul_add]
    exact Nat.add_le_add (pair_le w _) pay
  | left moves ih =>
    obtain ⟨_,_,_,_,_,le,_⟩ := old
    have idx := base.left
    rw [older_lower] at idx
    obtain ⟨eq,pay⟩ := ih before.left after.left le idx
    simp only [Accounts,relocate,Direct.relocate,eq,true_and,Nat.mul_add,Nat.mul_one]
    exact Nat.add_le_add unit pay
  | right moves ih =>
    obtain ⟨_,_,_,_,_,_,re,_⟩ := old
    have idx := base.right
    rw [older_upper] at idx
    obtain ⟨eq,pay⟩ := ih before.right after.right re idx
    simp only [Accounts,relocate,Direct.relocate,eq,true_and,Nat.mul_add,Nat.mul_one]
    exact Nat.add_le_add unit pay

theorem reframe_ok (world : World w X) (plan : Changes t t' a k)
    (after : Region X none t' p) (ch : Chain X t age fs p c)
    (short : t.height ≤ height w.w) (small : t'.height ≤ height w.w) :
    let b := Direct.reframe w a t' fs
    Accounts w b b.work (reframe w a t' fs) := by
  have unit := tariff_pos w
  induction fs generalizing age p c with
  | nil => exact ⟨rfl,by change 1 ≤ tariff w * 1; rw [Nat.mul_one]; exact unit⟩
  | cons b bs ih =>
    obtain ⟨before,f,A,cl,cb,prev,layer,_,_⟩ := ch
    obtain ⟨eq,pay⟩ := ih (after.older f) prev
    obtain ⟨_,_,base,_⟩ := Direct.reframe_ok world plan (after.older f) prev short small
    obtain ⟨ez,cz⟩ := relocate_ok world plan before after layer base.index
    dsimp only
    rw [reframe,Direct.reframe]
    simp only [Accounts,eq,ez,true_and,Nat.mul_add,Nat.mul_one]
    exact Nat.add_le_add (Nat.add_le_add unit cz) pay

end Interval.Direct.Meter
