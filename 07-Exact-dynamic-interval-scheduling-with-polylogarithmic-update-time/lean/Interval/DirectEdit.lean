module

public import Interval.DirectStage

@[expose] public section

namespace Interval.Direct

open OrderedKeys (Tree Token finish)
variable {τ : Domain}

def Covered (X : Times τ) : Edit τ.T → Prop
  | .put i => Known X i
  | .del _ => True

variable {X : Times τ} {w : Params} {t : Tree τ} {s : Core τ}
  {age c : Nat} {xs p : Pool τ.T} {i : Job τ.T} {e : Edit τ.T}

theorem Region.root_in (reg : Region X none t p) (m : i ∈ p) : finish i ∈ t.elements :=
  (reg.inTree _ m).resolve_left (by simp)

theorem Region.grow (reg : Region X none t p) (known : Known X i)
    (inserted : t.Good (finish i) (t.insert (finish i))) :
    Region X none (t.insert (finish i)).tree p := by
  refine ⟨⟨True.intro,inserted.ord,?_⟩,reg.seen,reg.order,?_⟩
  · intro x m
    rcases (inserted.has x).mp m with rfl | old
    · exact ⟨known.2,by simp [Above]⟩
    exact reg.axis.inside _ old
  · intro j m
    exact .inr ((inserted.has _).mpr (.inr (reg.root_in m)))

theorem put_ok (world : World w X) (active : Active w X age s xs c) (young : age < w.n)
    (legal : Legal w.n xs (.put i)) (known : Known X i) :
    Staged w X age (i::xs) c (put w s i) := by
  obtain ⟨p,old,chain,perm,ledger⟩ := active.ledger
  have bounds := active.bounds young chain perm
  have short := active.short (Nat.le_of_lt young)
  let g := s.tree.insert (finish i)
  have good := Tree.insert_good (finish i) active.balanced chain.zone.axis.order
  have sz : g.tree.size ≤ w.n+(age+1) := by
    have le := active.size
    rw [show g.tree.size = s.tree.size+1 from good.size]; omega
  have small := short_tree w good.shape (by change g.tree.size ≤ _; omega)
  have updated := chain.zone.grow known good
  have plan := path_changes (finish i) s.tree
  let a := path (finish i) s.tree
  let v := reframe w a g.tree s.frames
  obtain ⟨shrink,d,base,pay⟩ := reframe_bound world plan updated chain short small
  obtain ⟨lay,wt,funLe⟩ := shrink.save active.layout
  have live : Valid w.n (i::xs) := valid_edit active.valid legal
  have pm : ([i]++p).Perm (i::xs) := perm.cons i
  have fit : Fits X g.tree (i::xs) := by
    refine ⟨live.1,?_,?_⟩
    · intro j m
      rcases List.mem_cons.mp m with rfl | m
      · exact known
      exact updated.seen j (perm.symm.subset m)
    · intro j m
      rcases List.mem_cons.mp m with rfl | m
      · exact (good.has _).mpr (.inl rfl)
      exact updated.root_in (perm.symm.subset m)
  apply finish_ok (xs := [i]) (v := v) (fixed := 2+g.moved.length)
    world young live good.shape sz (active.slots.put legal) lay (wt.trans active.room)
    (base.later (Nat.zero_le _)) (fit.perm pm.symm) (Nat.le_refl _) pm
  · have cost := tree_cost bounds.2.1 short good.bill pay
      (u := 2+g.moved.length+v.work) (Nat.le_refl _)
    change fund w.w v.frames ≤ fund w.w s.frames at funLe
    change 2+g.moved.length+v.work+d+skew w.w g.tree.credit ≤
      old+skew w.w s.tree.credit+24576*rate w.w at cost
    rw [ledger]
    unfold cash
    dsimp only [g] at cost ⊢
    omega
  · have limit : g.moved.length ≤ 2*w.n :=
      Nat.le_trans good.localSize (by have := active.size; omega)
    exact tree_cap limit bounds.1 bounds.2.2 pay (Nat.le_refl _)

theorem del_ok (world : World w X) (active : Active w X age s xs c) (young : age < w.n)
    (mem : i ∈ xs) : Staged w X age (without xs i.key) c (del w s i) := by
  obtain ⟨p,old,chain,perm,ledger⟩ := active.ledger
  have bounds := active.bounds young chain perm
  have short := active.short (Nat.le_of_lt young)
  have keys : Unique p := (perm.symm.map _).nodup active.valid.1
  have exc := unique_removal keys (perm.symm.subset mem)
  have after := chain.zone.remove exc
  let v := pop w s.tree i s.frames
  obtain ⟨shrink,d,base,pay⟩ := pop_ok world short chain exc
  obtain ⟨lay,wt,funLe⟩ := shrink.save active.layout
  have live : Valid w.n (without xs i.key) :=
    valid_edit (e := .del i.key) active.valid (List.mem_map.mpr ⟨i,mem,rfl⟩)
  have pm : ([] ++ without p i.key).Perm (without xs i.key) := without_perm _ perm
  have fit : Fits X s.tree (without p i.key) :=
    ⟨(pm.symm.map _).nodup live.1,after.seen,fun _ m => after.root_in m⟩
  apply finish_ok (xs := []) (v := v) (fixed := 2)
    world young live active.balanced (by have := active.size; omega)
    (active.slots.del (active.valid.2.2 _ mem)) lay (wt.trans active.room)
    base fit (Nat.zero_le _) pm
  · have cost := tree_cost (k := 0) (g := s.tree.credit) (g' := s.tree.credit)
      bounds.2.1 short (by omega) (v := v.work) (c := old) (c' := d)
      (by rw [Nat.add_zero, Nat.mul_succ]; exact Nat.le_trans pay (by omega)) (u := 2+v.work)
      (Nat.le_refl _)
    change fund w.w v.frames ≤ fund w.w s.frames at funLe
    rw [ledger]
    unfold cash
    omega
  · apply tree_cap (k := 0) (v := v.work) (Nat.zero_le _) bounds.1 bounds.2.2 _ (Nat.le_refl _)
    rw [Nat.add_zero,Nat.mul_succ]
    exact Nat.le_trans pay (by omega)

theorem stage_ok (world : World w X) (active : Active w X age s xs c) (young : age < w.n)
    (legal : Legal w.n xs e) (covered : Covered X e) :
    Staged w X age (applyEdit xs e) c (stage w s e) := by
  cases e with
  | put i => exact put_ok world active young legal covered
  | del k =>
    obtain ⟨i, mem, rfl⟩ := List.mem_map.mp legal
    rw [stage,active.slots.get active.valid mem]
    exact del_ok world active young mem

end Interval.Direct
