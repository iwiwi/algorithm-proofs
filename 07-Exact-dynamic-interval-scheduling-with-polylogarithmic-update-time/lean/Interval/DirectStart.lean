module

public import Interval.DirectEdit

@[expose] public section

/-! Sort the initial finish tokens, build a median tree with zero
skew credit and install one base layer. Reset also enumerates the
members of the old stack. No tombstones cross the reset. -/
namespace Interval.Direct

open OrderedKeys (Slots Tracks Tree Token finish)
variable {τ : Domain}

def initial (xs : Pool τ.T) : Tree τ :=
  Tree.median xs.length ((arrange xs).map finish)

def dictionary (w : Params) : Pool τ.T → Slots τ
  | [] => .nil
  | i :: xs => (dictionary w xs).set (some i) w.w i.key

def beginEpoch (w : Params) (xs : Pool τ.T) : Transaction τ :=
  let t := initial xs
  let v := push w t (w.w+1) xs []
  ⟨⟨t,v.frames,dictionary w xs⟩,2+xs.length+v.work⟩

def reset (w : Params) (s : Core τ) : Transaction τ :=
  let u := beginEpoch w (members s.frames)
  ⟨u.core,listing s.frames + u.work⟩

variable {w : Params} {X Y : Times τ} {xs : Pool τ.T}
  {age c : Nat} {s : Core τ}

theorem dictionary_ok (v : Valid w.n xs) : Tracks w (dictionary w xs) xs := by
  induction xs with
  | nil => exact Tracks.nil _
  | cons i xs ih =>
    obtain ⟨tail, legal⟩ := OrderedKeys.valid_tail (p := w) v
    exact (ih tail).put legal

theorem initial_ok (known : Seen X xs) (v : Valid w.n xs) :
    (initial xs).balanced ∧ (initial xs).size = xs.length ∧ (initial xs).credit = 0 ∧
      Axis X none (initial xs) ∧ Fits X (initial xs) (xs ++ []) := by
  have size : ((arrange xs).map finish).length = xs.length := by
    rw [List.length_map,(arrange_perm _).length_eq]
  have exactT : (initial xs).Exact ((arrange xs).map finish) :=
    Tree.median_exact (Nat.le_of_eq size)
  rw [List.append_nil]
  refine ⟨exactT.1,(Tree.exact_size exactT).trans size,exactT.2.2,
    ⟨True.intro,?_,?_⟩,v.1,known,?_⟩
  · rw [Tree.ordered,exactT.2.1,OrderedKeys.SortedTokens,List.pairwise_map]
    exact (arrange_order v.1).imp fun h => Token.weak h
  · rw [exactT.2.1]
    intro x m
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp m
    exact ⟨(known _ ((arrange_perm xs).subset hj)).2,by simp [Above]⟩
  · intro i m
    rw [exactT.2.1]
    exact List.mem_map.mpr ⟨i,(arrange_perm xs).symm.subset m,rfl⟩

theorem begin_ok (world : World w X) (known : Seen X xs) (live : Valid w.n xs) :
    ∃ money, Active w X 0 (beginEpoch w xs).core xs money ∧
      (beginEpoch w xs).work + money ≤ 1024*scale w.w xs.length := by
  obtain ⟨bal,size,zero,axis,fit⟩ := initial_ok known live
  have len := live.2.1
  have short := short_tree w bal (by omega)
  have nil : Chain X (initial xs) (2^(w.w+1)) [] [] 0 :=
    ⟨⟨axis,by simp [Seen],.nil,by simp⟩,rfl,rfl⟩
  obtain ⟨q,credit,chain,perm,count,bill⟩ := push_ok (w.w+1) world short nil fit
  rw [List.append_nil] at perm
  refine ⟨credit, ⟨live,bal,?_,dictionary_ok live,?_,?_,q,credit,chain,perm,?_⟩,?_⟩
  · change (initial xs).size ≤ _; omega
  · refine ⟨Nat.zero_le _,Nat.le_refl _,?_,True.intro⟩
    have bound := w.fits
    change (build w none (initial xs) xs (current [])).patch.bag.jobs.length ≤ 2^(w.w+1)
    rw [count,Nat.pow_succ]
    omega
  · simp [beginEpoch,push,weight]
  · simp [beginEpoch,push,cash,fund,reserve,skew,zero]
  · have rate := factor_cap (d := w.w) (n := xs.length) (Nat.le_succ _)
    have low : xs.length+1 ≤ scale w.w xs.length := (Fast.scale_le ..).2
    simp only [beginEpoch]
    omega

theorem reset_ok (active : Active w X age s xs c) (ageLe : age ≤ w.n)
    (world : World w Y) (seen : Seen Y xs) :
    ∃ money, Active w Y 0 (reset w s).core xs money ∧
      (reset w s).work + money ≤ 2048*scale w.w w.n := by
  have pm := active.contents
  have v := active.valid
  have valid : Valid w.n (members s.frames) :=
    ⟨(pm.symm.map _).nodup v.1, by rw [pm.length_eq]; exact v.2.1,
      fun _ m => v.2.2 _ (pm.subset m)⟩
  obtain ⟨money,newer,bill⟩ := begin_ok world (fun _ h => seen _ (pm.subset h)) valid
  obtain ⟨p,_,chain,perm,_⟩ := active.ledger
  have cost := chain.listing (active.short ageLe)
  have count := (active.layout.age active.room).2
  have le := v.2.1
  rw [perm.length_eq] at cost
  have factorLe := factor_cap (d := w.w) (t := xs.length) (n := w.n) (by omega)
  have width : scale w.w xs.length ≤ scale w.w w.n :=
    Nat.mul_le_mul_left _ (Nat.succ_le_succ le)
  have cap : w.n+1 ≤ scale w.w w.n := (Fast.scale_le ..).2
  rw [pm.length_eq] at bill
  exact ⟨money,newer.perm pm,by simp only [reset]; omega⟩

end Interval.Direct
