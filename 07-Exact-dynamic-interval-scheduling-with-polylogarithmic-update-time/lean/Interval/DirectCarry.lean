module

public import Interval.DirectPop

@[expose] public section

namespace Interval.Direct
open OrderedKeys (Tree)
variable {τ : Domain}

def carry (w : Params) (t : Tree τ) (r : Nat)
    (xs : Pool τ.T) : Frames τ → Update τ
  | [] => push w t r xs []
  | b :: bs =>
    if b.rank = r then
      let u := carry w t (r+1) (xs ++ b.items) bs
      ⟨u.frames,1+xs.length+b.patch.bag.cost+u.work⟩
    else push w t r xs (b :: bs)

def Carried (X : Times τ) (d : Nat) (t : Tree τ) (r : Nat)
    (xs p : Pool τ.T) (s : Frames τ) (c : Nat) (u : Update τ) : Prop :=
  Layout d r u.frames ∧ weight u.frames = 2^r + weight s ∧
  ∃ q c', Chain X t 0 u.frames q c' ∧ q.Perm (xs ++ p) ∧
    u.work + c' + fund d u.frames ≤
      c + fund d s + (reserve d r + factor d) * xs.length + 2 * (s.length+1) ∧
    u.work + c' ≤ c + 2 + factor d * (xs ++ p).length + factor d * p.length +
      s.length * (2 + (xs ++ p).length)

variable {X : Times τ} {w : Params} {t : Tree τ} {r c : Nat}
  {s : Frames τ} {xs p : Pool τ.T}

theorem rank_le {d : Nat} (space : 2^r + weight s < 2^(d+2)) : r ≤ d+1 := by
  by_cases h : d+2 ≤ r
  · have := Nat.pow_le_pow_right (n := 2) (by decide) h
    omega
  omega

theorem push_base (world : World w X) (short : t.height ≤ height w.w)
    (chain : Chain X t (2^r) s p c) (lay : Layout w.w (r+1) s)
    (fit : Fits X t (xs ++ p)) (size : xs.length ≤ 2^r)
    (room : 2^r + weight s < 2^(w.w+2)) :
    Carried X w.w t r xs p s c (push w t r xs s) := by
  obtain ⟨q, c', ch, perm, len, bill⟩ := push_ok r world short chain fit
  refine ⟨⟨Nat.le_refl _, rank_le room, by rw [← len] at size; exact size, lay⟩,
    rfl, q, c', ch, perm, ?_, ?_⟩
  · simp only [push, fund, Frame.items, len, Nat.add_mul] at bill ⊢
    omega
  · rw [List.length_append, Nat.mul_add]
    omega

theorem carry_ok (world : World w X) (short : t.height ≤ height w.w)
    (chain : Chain X t (2^r) s p c) (lay : Layout w.w r s)
    (fit : Fits X t (xs ++ p)) (size : xs.length ≤ 2^r)
    (room : 2^r + weight s < 2^(w.w+2)) :
    Carried X w.w t r xs p s c (carry w t r xs s) := by
  induction s generalizing p xs r c with
  | nil =>
    rw [carry]
    exact push_base world short chain True.intro fit size room
  | cons b bs ih =>
    obtain ⟨minR, maxR, cap, tailLayout⟩ := lay
    rw [carry]
    split
    next eq =>
      obtain ⟨reg,f,A,cl,cb,base,layer,_,ec⟩ := chain
      have own := layer.here.payload
      have items : b.items = localJobs X f p := own.items (ord_jobs reg.order X f)
      have unitLe : 3*(t.height+1) ≤ factor w.w := by unfold factor height at *; omega
      have ticks : b.patch.bag.cost ≤ 1 + factor w.w * b.items.length := by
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
      obtain ⟨lay', wt', q, c', ch', pm', pay, live⟩ := ih base tailLayout fit' size' room'
      simp only [Nat.succ_eq_add_one] at pay live
      have lo : Layout w.w r (carry w t (r+1) (xs ++ b.items) bs).frames := by
        generalize (carry w t (r+1) (xs ++ b.items) bs).frames = fs at lay' ⊢
        cases fs with
        | nil => trivial
        | cons fr rest => exact ⟨by have := lay'.1; omega, lay'.2⟩
      refine ⟨lo, wt'.trans tw, q, c', ch', pm'.trans pm, ?_, ?_⟩
      · rw [List.length_append, Nat.mul_add] at pay
        simp only [fund, eq, reserve_step rank, List.length_cons]
        simp only [Nat.add_mul, Nat.mul_assoc 2 (factor w.w)] at pay ⊢
        omega
      · rw [pm.length_eq] at live
        have len := step.length_eq
        rw [List.length_append] at len
        have boxed := congrArg (fun n => factor w.w * n) len
        simp only [Nat.mul_add] at boxed
        rw [List.length_cons, Nat.succ_mul]
        have size := List.length_append (as := xs) (bs := p)
        dsimp only
        omega
    next neq =>
      exact push_base world short chain ⟨by omega, maxR, cap, tailLayout⟩ fit size room

end Interval.Direct
