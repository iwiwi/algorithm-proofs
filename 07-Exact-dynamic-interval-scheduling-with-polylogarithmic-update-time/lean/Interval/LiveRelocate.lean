module

public import Interval.LiveSweep

@[expose] public section

namespace Interval.Live
open Direct
open OrderedKeys (Tree Token)
variable {τ : Domain}

def relocate (w : Params) (z : Fence τ) : Path → Tree τ → Book τ → Spine τ → Construction τ
  | [], t, u, s =>
    let b := build w z t u.bag.jobs s
    ⟨b.patch,u.bag.cost + b.work,b.heap,max (3*u.bag.count) b.temp⟩
  | true :: a, .node _ x l _, u, s =>
    let b := relocate w z a l u.left s.left
    ⟨.fork x u.top.table b.patch u.right,1+b.work,1+b.heap,b.temp⟩
  | false :: a, .node _ x _ r, u, s =>
    let b := relocate w (some x) a r u.right s.right
    ⟨.fork x u.top.table u.left b.patch,1+b.work,1+b.heap,b.temp⟩
  | _ :: _, .empty, u, _ => ⟨u,1,1,0⟩


def unit (h : Nat) := 16*(h+1)

def moving (h k len n : Nat) := 2+len+2048*(k+1)+unit h*n

def Relocated (X : Times τ) (w : Params) (z : Fence τ) (t t' : Tree τ) (p : Pool τ.T)
    (f : Fresh) (A : List Nat) (c h k : Nat) (a : Path) (b : Construction τ) : Prop :=
  ∃ D d, Layer X z t' p f b.patch D d ∧ Within D A ∧
    b.work + block w*c ≤
      block w*(moving h k a.length (affected a t (localJobs X f p)) + d) ∧
    Bill X f z t' [] p (A.length+1) b.heap ∧ b.temp ≤ 3*(localJobs X f p).length

variable {X : Times τ} {w : Params} {z : Fence τ} {a : Path}
  {t t' : Tree τ} {p : Pool τ.T} {f : Fresh} {A : List Nat}
  {k h c : Nat} {u : Book τ} {s : Spine τ}


theorem relocate_price {x y k i d n : Nat}
    (work : x ≤ buildTime w h n i d)
    (copy : y ≤ 1+3*(h+1)*n) (old : c ≤ 2048*(k+1)) :
    y+x+block w*c ≤ block w*(moving h k 0 n + d) := by
  have extra : y+4*h*n ≤ block w*(1+8*(h+1)*n) := by
    apply Nat.le_trans _ (Nat.le_mul_of_pos_left _ (block_pos w))
    simp only [Nat.mul_assoc,Nat.add_mul,Nat.one_mul] at copy ⊢
    omega
  have size : (1+8*min (h*n) i+d)+(1+8*(h+1)*n)+c ≤ moving h k 0 n+d := by
    unfold moving unit
    simp only [Nat.mul_assoc,Nat.add_mul,Nat.one_mul] at old ⊢
    omega
  have := Nat.mul_le_mul_left (block w) size
  rw [Nat.mul_add _ _ c,Nat.mul_add _ _ (1+8*(h+1)*n)] at this
  unfold buildTime at work
  omega

theorem relocate_step {x n d cl cr lc prev : Nat}
    (bill : x+block w*cl ≤ block w*(moving h k n d + lc))
    (eq : c = cl+cr+prev) :
    1+x+block w*c ≤ block w*(moving h k (n+1) d + (lc+cr+prev)) := by
  have e : moving h k (n+1) d = moving h k n d + 1 := by unfold moving; omega
  rw [eq,e]
  have := block_pos w
  simp only [Nat.mul_add,Nat.mul_one] at bill ⊢
  omega

theorem relocate_ok (world : World w X) (plan : Changes t t' a k)
    (before : Region X z t p) (after : Region X z t' p)
    (old : Layer X z t p f u A c) (base : Index X z t' (older X f p) s)
    (short : t.height ≤ h) (small : t'.height ≤ h) (top : h ≤ Direct.height w.w)
    (bal : t.balanced) (newBal : t'.balanced) :
    Relocated X w z t t' p f A c h k a (relocate w z a t' u s) := by
  induction plan generalizing z p u s A c with
  | here t t' =>
    have own := old.here.payload
    have contents := own.items (before.order.filter _)
    obtain ⟨d,good,bill,heap,temp⟩ := build_ok (xs:=u.bag.jobs) world after base
      (List.Perm.of_eq contents) small top newBal
    have previous := old.linear before bal
    have cap := Nat.mul_le_mul_right (localJobs X f p).length (Nat.mul_le_mul_left 3
      (Nat.add_le_add_right short 1))
    have copy := Nat.le_trans own.bill (Nat.add_le_add_left cap 1)
    refine ⟨_,d,good,old.here.contains,?_,heap.more (Nat.le.step old.here.contains.size),?_⟩
    · rw [bal.length]
      exact relocate_price bill copy previous
    · simp only [relocate,own.count_eq]; omega
  | @left m n k x l l' r a moves ih =>
    rw [Tree.height] at short small
    obtain ⟨prior,L,R,cl,cr,le,re,limit,balEq⟩ := old
    have idx := base.left
    rw [older_lower] at idx
    obtain ⟨D,d,newer,held,bill,heap,temp⟩ := ih before.left after.left le idx
      (by omega) (by omega) bal.2.2.2.1 newBal.2.2.2.1
    have sub := (held.append (Within.refl R)).trans limit
    have cap := limit.size
    rw [List.length_append] at cap
    refine ⟨A,_,Layer.fork after newer re prior.data prior.above sub,Within.refl _,?_,?_,?_⟩
    · simp only [relocate,affected,List.length_cons,jobs_lower]
      exact relocate_step bill balEq
    · exact Bill.routeL heap (by omega) (Nat.succ_pos _)
    · have := congrArg List.length (local_parts before.order x X f)
      rw [List.length_append] at this
      simp only [relocate]; omega
  | @right m n k x l r r' a moves ih =>
    rw [Tree.height] at short small
    obtain ⟨prior,L,R,cl,cr,le,re,limit,balEq⟩ := old
    have idx := base.right
    rw [older_upper] at idx
    obtain ⟨D,d,newer,held,bill,heap,temp⟩ := ih before.right after.right re idx
      (by omega) (by omega) bal.2.2.2.2 newBal.2.2.2.2
    have sub := ((Within.refl L).append held).trans limit
    have cap := limit.size
    rw [List.length_append] at cap
    refine ⟨A,_,Layer.fork after le newer prior.data prior.above sub,Within.refl _,?_,?_,?_⟩
    · simp only [relocate,affected,List.length_cons,jobs_upper]
      rw [Nat.add_comm cl cr] at balEq
      rw [Nat.add_comm cl d]
      exact relocate_step bill balEq
    · exact Bill.routeR heap (by omega) (Nat.succ_pos _)
    · have := congrArg List.length (local_parts before.order x X f)
      rw [List.length_append] at this
      simp only [relocate]; omega

end Interval.Live
