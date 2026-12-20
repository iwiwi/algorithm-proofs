module

public import Interval.LivePush

@[expose] public section

namespace Interval.Live
open Direct
open OrderedKeys (Tree)
variable {τ : Domain}

variable {X : Times τ} {w : Params} {t : Tree τ} {r c : Nat}
  {s : Frames τ} {xs p : Pool τ.T}


theorem allocation_step {d : Nat} (rank : r ≤ d) :
    allocated d (r+1)+2*(Direct.factor d*2^r)+2^r ≤
      allocated d r + Direct.reserve d r*2^r := by
  unfold allocated
  rw [Direct.reserve_step rank,Nat.pow_succ]
  simp only [Nat.add_mul,← Nat.mul_assoc]
  rw [Nat.mul_assoc 2 (Direct.factor d)]
  omega

theorem carry_step {work cb cl next k out bs : Nat}
    (rank : r ≤ w.w)
    (step : work+block w*(cb+out) ≤
      block w*(next+k+allocated w.w (r+1)+2*(bs+1)))
    (drop : cl ≤ Direct.factor w.w*2^r)
    {n extra : Nat} (size : n ≤ 2^r) (ticks : extra ≤ 1+Direct.factor w.w*2^r) :
    1+n+extra+work+block w*(cl+cb+out) ≤
      block w*(next+(Direct.reserve w.w r*2^r+k)+allocated w.w r+2*(bs+1+1)) := by
  have sz := allocation_step rank
  have total : 1+n+extra+cl+(next+k+allocated w.w (r+1)+2*(bs+1)) ≤
      next+(Direct.reserve w.w r*2^r+k)+allocated w.w r+2*(bs+1+1) := by omega
  have top := Nat.mul_le_mul_left (block w) total
  have copy := Nat.le_mul_of_pos_left (1+n+extra) (block_pos w)
  rw [Nat.mul_add _ (1+n+extra+cl),Nat.mul_add _ (1+n+extra)] at top
  rw [Nat.add_assoc cl,Nat.mul_add _ cl]
  omega

theorem carry_ok (world : World w X) (short : t.height ≤ Direct.height w.w)
    (bal : t.balanced) (small : t.size ≤ 2*w.n)
    (chain : Chain X t (2^r) s p c) (lay : Layout w.w r s)
    (fit : Direct.Fits X t (xs ++ p)) (size : xs.length ≤ 2^r)
    (room : 2^r + weight s < 2^(w.w+2)) :
    Carried X w t r xs p s c (carry w t r xs s) := by
  induction s generalizing p xs r c with
  | nil =>
    rw [carry]
    exact push_base world short bal small chain True.intro fit size room
  | cons b bs ih =>
    obtain ⟨minR, maxR, cap, tailLayout⟩ := lay
    rw [carry]
    split
    next eq =>
      obtain ⟨reg,f,A,cl,cb,base,layer,space,ec⟩ := chain
      have own := layer.here.payload
      have items : b.items = localJobs X f p := own.items (ord_jobs reg.order X f)
      have unitLe : 3*(t.height+1) ≤ Direct.factor w.w := by unfold Direct.factor Direct.height at *; omega
      have ticks : b.patch.bag.cost ≤ 1 + Direct.factor w.w * b.items.length := by
        rw [items]
        exact Nat.le_trans own.bill (Nat.add_le_add_left (Nat.mul_le_mul_right _ unitLe) 1)
      have step : (b.items ++ older X f p).Perm p :=
        by rw [items]; exact split_perm X f p
      have pm : ((xs ++ b.items) ++ older X f p).Perm (xs ++ p) := by
        rw [List.append_assoc]
        exact step.append_left _
      have fit' := fit.perm pm.symm
      have tw : 2^(r+1) + weight bs = 2^r + weight (b :: bs) := by
        rw [weight, eq, Nat.pow_succ]; omega
      have room' : 2^(r+1) + weight bs < 2^(w.w+2) := by rw [tw]; exact room
      have rank : r ≤ w.w := by have := rank_le room'; omega
      rw [eq] at cap tailLayout
      have size' : (xs ++ b.items).length ≤ 2^(r+1) := by
        rw [List.length_append, Nat.pow_succ]; omega
      rw [eq, ← Nat.mul_two, ← Nat.pow_succ] at base
      obtain ⟨lay', wt', q, c', ch', pm', pay,heap,temp⟩ := ih base tailLayout fit' size' room'
      simp only [Nat.succ_eq_add_one] at pay heap temp
      have lo : Layout w.w r (carry w t (r+1) (xs ++ b.items) bs).frames := by
        generalize (carry w t (r+1) (xs ++ b.items) bs).frames = fs at lay' ⊢
        cases fs with
        | nil => trivial
        | cons fr rest => exact ⟨by have := lay'.1; omega, lay'.2⟩
      refine ⟨lo, wt'.trans tw, q, c', ch', pm'.trans pm, ?_,heap,?_⟩
      · have old := frame_phi layer reg short space (Nat.le_of_eq (by rw [eq]))
          (by rw [eq]; exact cap)
        rw [eq] at old
        have bound := Nat.le_trans ticks (Nat.add_le_add_left (Nat.mul_le_mul_left _ cap) 1)
        simp only [fund,eq,ec,List.length_cons]
        exact carry_step rank pay old size bound
      · have count : b.patch.bag.count = b.items.length := by rw [items,own.count_eq]
        have total := step.length_eq
        rw [List.length_append] at temp total
        simp only [count]
        omega
    next neq =>
      exact push_base world short bal small chain ⟨by omega,maxR,cap,tailLayout⟩ fit size room

end Interval.Live
