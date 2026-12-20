module

public import Interval.RebuildPath

@[expose] public section

/-!
Rebuild the changed region in a single frame against its already
relocated base. All ancestor page objects, including blank areas,
remain valid. Only their links to the spatial children change.
-/
namespace Interval.Direct
open OrderedKeys (Tree Token)

variable {τ : Domain}

def relocate (w : Params) (z : Fence τ) : Path → Tree τ → Book τ → IndexTree τ → Built τ
  | [], t, u, s =>
    let b := build w z t u.bag.jobs s
    ⟨b.patch,u.bag.cost + b.work⟩
  | true :: a, .node _ _ l _, u, s =>
    let b := relocate w z a l u.left s.left
    ⟨.fork u.top b.patch u.right,1+b.work⟩
  | false :: a, .node _ x _ r, u, s =>
    let b := relocate w (some x) a r u.right s.right
    ⟨.fork u.top u.left b.patch,1+b.work⟩
  | _ :: _, .empty, u, _ => ⟨u,1⟩

def unit (h : Nat) := Fast.fee h + 3*(h+1)

def Relocated (X : Times τ) (z : Fence τ) (t t' : Tree τ) (p : Pool τ.T)
    (f : Fresh) (A : List Nat) (c h : Nat) (a : Path) (b : Built τ) : Prop :=
  ∃ D d, Layer X z t' p f b.patch D d ∧ Within D A ∧
    b.work + d ≤ c + 2 + a.length + unit h * affected a t (localJobs X f p)

variable {X : Times τ} {w : Params} {z : Fence τ} {a : Path}
  {t t' : Tree τ} {p : Pool τ.T} {f : Fresh} {A : List Nat}
  {k h c : Nat} {u : Book τ} {s : IndexTree τ}

theorem relocate_ok (world : World w X) (plan : Changes t t' a k)
    (before : Region X z t p) (after : Region X z t' p)
    (old : Layer X z t p f u A c) (base : Index X z t' (older X f p) s)
    (short : t.height ≤ h) (small : t'.height ≤ h) :
    Relocated X z t t' p f A c h a (relocate w z a t' u s) := by
  induction plan generalizing z p u s A c with
  | here t t' =>
    have own := old.here.payload
    have contents := own.items (before.order.filter _)
    obtain ⟨d, good, bill⟩ := build_ok (xs := u.bag.jobs) world after base
      (List.Perm.of_eq contents) small
    refine ⟨_, d, good, old.here.contains, ?_⟩
    have cap := Nat.mul_le_mul_right (localJobs X f p).length (Nat.mul_le_mul_left 3
      (Nat.add_le_add_right short 1))
    have amount := own.bill
    simp only [relocate,affected,List.length_nil,unit,Nat.add_mul]
    omega
  | @left m n k x l l' r a moves ih =>
    rw [Tree.height] at short small
    obtain ⟨prior,L,R,cl,cr,le,re,limit,bal⟩ := old
    have idx := base.left
    rw [older_lower] at idx
    obtain ⟨D,d,newer,held,bill⟩ := ih before.left after.left le idx (by omega) (by omega)
    have sub := (held.append (Within.refl R)).trans limit
    refine ⟨A,_,Layer.fork after newer re prior.data prior.above sub,Within.refl _,?_⟩
    simp only [relocate,affected,List.length_cons,jobs_lower]
    omega
  | @right m n k x l r r' a moves ih =>
    rw [Tree.height] at short small
    obtain ⟨prior,L,R,cl,cr,le,re,limit,bal⟩ := old
    have idx := base.right
    rw [older_upper] at idx
    obtain ⟨D,d,newer,held,bill⟩ := ih before.right after.right re idx (by omega) (by omega)
    have sub := ((Within.refl L).append held).trans limit
    refine ⟨A,_,Layer.fork after le newer prior.data prior.above sub,Within.refl _,?_⟩
    simp only [relocate,affected,List.length_cons,jobs_upper]
    omega

end Interval.Direct
