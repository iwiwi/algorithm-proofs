module

public import RangeMode.AgCursor

@[expose] public section

namespace RangeMode.AG
open Thin Rule Bulk Digits

theorem view_join (m : Mem) (i j : Nat) :
    view (view m i) j=view m (i+j) := by
  funext k; simp [view,Nat.add_assoc]

namespace Cursor

variable {q : Cursor} {n : Nat} (P : Product) (f : Bulk.Factors) (m : Mem)

theorem value_more (ht : 0<q.t) (hs : 0<q.s) :
    (q.ownChild P).value P f m + six (fun a b => (q.sharedChild P a b).value P f m) =
    q.value P f m := by
  have he : q.unsigned P f m =
      six (fun a b => (q.sharedChild P a b).unsigned P f m) - (q.ownChild P).unsigned P f m := by
    cases q with
    | mk t s off code stride i j neg rank =>
      change 0<t at ht; change 0<s at hs
      cases t with
      | zero => omega
      | succ t =>
        cases s with
        | zero => omega
        | succ s =>
          simp only [unsigned,ownChild,sharedChild,pWidth,sWidth,Nat.add_sub_cancel]
          rw [descend]
          simp only [Work.charge,combine,view_join]
  unfold value
  rw [he]
  exact negate_fork _ _ _

theorem listed_one (h : q.t=0 ∨ q.s=0) (n : Nat) :
    sumI (leaves q.t q.s) (q.listed P f m n) = q.value P f m := by
  have he : leaves q.t q.s=1 := by
    rcases h with ht|hs
    · rw [ht]; cases q.s <;> rfl
    rw [hs,leaves]
  rw [he,sumI,sumI,Int.zero_add,listed,walk_done (q.putRank 0) P n h]
  rfl

theorem leaf_split (ht : 0<q.t) (hs : 0<q.s) :
    leaves q.t q.s = q.pCount+6*q.sCount := by
  unfold pCount sCount
  cases ht' : q.t with
  | zero => omega
  | succ t =>
    cases hs' : q.s with
    | zero => omega
    | succ s => rfl

theorem listed_split (ht : 0<q.t) (hs : 0<q.s) (n : Nat) :
    sumI (leaves q.t q.s) (q.listed P f m (n+1)) =
    sumI q.pCount ((q.ownChild P).listed P f m n) +
    six (fun a b => sumI q.sCount ((q.sharedChild P a b).listed P f m n)) := by
  rw [leaf_split ht hs]
  apply sum_fork
  · intro j hj
    rw [listed,walk_head,pick_own P ht hs hj]; rfl
  intro a _ b hb j hj
  rw [listed,walk_head,pick_shared P ht hs hb hj]; rfl

theorem listed_value (h : q.t≤n) :
    sumI (leaves q.t q.s) (q.listed P f m n) = q.value P f m := by
  induction n generalizing q with
  | zero => exact listed_one P f m (Or.inl (Nat.eq_zero_of_le_zero h)) _
  | succ n ih =>
    by_cases ht : q.t=0
    · exact listed_one P f m (Or.inl ht) _
    by_cases hs : q.s=0
    · exact listed_one P f m (Or.inr hs) _
    have ht' := Nat.pos_of_ne_zero ht
    have hs' := Nat.pos_of_ne_zero hs
    have hx : q.t-1≤n := by omega
    have hp : sumI q.pCount ((q.ownChild P).listed P f m n) =
        (q.ownChild P).value P f m := ih (q:=q.ownChild P) hx
    have hu (a b : Nat) : sumI q.sCount ((q.sharedChild P a b).listed P f m n) =
        (q.sharedChild P a b).value P f m := ih (q:=q.sharedChild P a b) hx
    rw [listed_split P f m ht' hs',hp]
    simp only [hu]
    exact value_more P f m ht' hs'

end Cursor

theorem sum_descend (P : Product) (f : Bulk.Factors) (m : Mem) (i j : Nat) :
    sumI (leaves P.depth P.s) ((root P i j).listed P f m P.depth) =
      (descend P.m P.r P.c f P.depth P.s m 0 1 i j).val := by
  have e := Cursor.listed_value (q:=root P i j) P f m (n:=P.depth) (Nat.le_refl _)
  have h : view m 0=m := by funext k; simp [view]
  exact e.trans (by simp only [Cursor.value,Cursor.unsigned,root,h,negate]; rfl)

end RangeMode.AG
