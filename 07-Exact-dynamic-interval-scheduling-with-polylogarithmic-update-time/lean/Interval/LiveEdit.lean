module

public import Interval.LivePrices

@[expose] public section

namespace Interval.Live
open Direct
open OrderedKeys (Tree Token finish)
variable {τ : Domain}

variable {X : Times τ} {w : Params} {t : Tree τ} {s : Core τ}
  {age c : Nat} {xs p : Pool τ.T} {i : Job τ.T} {e : Edit τ.T}

theorem put_ok (world : World w X) (narrow : Narrow w) (active : Active w X age s xs c) (young : age < w.n)
    (legal : Legal w.n xs (.put i)) (known : Known X i) :
    Staged w X age (i::xs) c (put w s i) := by
  obtain ⟨p,old,chain,perm,ledger⟩ := active.ledger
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
  obtain ⟨shrink,d,base,pay,heap,temp⟩ := reframe_bound world plan updated chain short small
    active.balanced good.shape (by change g.tree.size ≤ _; omega) active.layout
  obtain ⟨lay,wt,funLe⟩ := shrink.save active.layout
  have live : Valid w.n (i::xs) := valid_edit active.valid legal
  have pm : ([i]++p).Perm (i::xs) := perm.cons i
  have fit : Direct.Fits X g.tree (i::xs) := by
    refine ⟨live.1,?_,?_⟩
    · intro j m
      rcases List.mem_cons.mp m with rfl | m
      · exact known
      exact updated.seen j (perm.symm.subset m)
    · intro j m
      rcases List.mem_cons.mp m with rfl | m
      · exact (good.has _).mpr (.inl rfl)
      exact updated.root_in (perm.symm.subset m)
  apply finish_ok (xs := [i]) (v := v) (fixed := Meter.putPrice w (finish i) s.tree a g.moved.length)
    world narrow young live good.shape sz (active.slots.put legal) lay (wt.trans active.room)
    (base.later (Nat.zero_le _)) (fit.perm pm.symm) (Nat.le_refl _) pm
  · exact before_price short good.bill (Nat.le_of_eq good.size) ledger funLe
      (put_price active.balanced short small) pay
  · apply Nat.le_trans heap
    have lim : 2*2^(w.w+1) ≤ 8*w.n := by rw [Nat.pow_succ]; unfold Narrow at narrow; omega
    have := Retention.allowance_mono (8*w.n) lim
    have := Retention.diagonal (8*w.n)
    have := w.pos
    have := active.layout.budget.1
    unfold quota at this
    unfold stackCap
    omega
  · have := active.valid.2.1
    rw [perm.length_eq] at temp
    exact Nat.le_trans temp (Nat.mul_le_mul_left _ this)

theorem del_ok (world : World w X) (narrow : Narrow w) (active : Active w X age s xs c) (young : age < w.n)
    (mem : i ∈ xs) : Staged w X age (without xs i.key) c (del w s i) := by
  obtain ⟨p,old,chain,perm,ledger⟩ := active.ledger
  have short := active.short (Nat.le_of_lt young)
  have keys : Unique p := (perm.symm.map _).nodup active.valid.1
  have exc := unique_removal keys (perm.symm.subset mem)
  have after := chain.zone.remove exc
  let v := pop w s.tree i s.frames
  obtain ⟨shrink,d,base,pay,heap,temp⟩ := pop_ok world short active.balanced (by have := active.size; omega)
    active.layout (Nat.zero_le _) chain exc
  obtain ⟨lay,wt,funLe⟩ := shrink.save active.layout
  have live : Valid w.n (without xs i.key) :=
    valid_edit (e := .del i.key) active.valid (List.mem_map.mpr ⟨i,mem,rfl⟩)
  have pm : ([] ++ without p i.key).Perm (without xs i.key) := without_perm _ perm
  have fit : Direct.Fits X s.tree (without p i.key) :=
    ⟨(pm.symm.map _).nodup live.1,after.seen,fun _ m => after.root_in m⟩
  apply finish_ok (xs := []) (v := v) (fixed := 3+2*line w)
    world narrow young live active.balanced (by have := active.size; omega)
    (active.slots.del (active.valid.2.2 _ mem)) lay (wt.trans active.room)
    base fit (Nat.zero_le _) pm
  · refine before_price (k:=0) short (by omega) (Nat.le_succ _) ledger funLe ?_
      (Nat.le_trans pay (Nat.mul_le_mul_left _ (Nat.add_le_add_right (pop_price active.layout.length) _)))
    unfold block line
    omega
  · exact Nat.le_trans heap (active.layout.grants_le narrow)
  · rw [temp]; exact Nat.zero_le _

theorem stage_ok (world : World w X) (narrow : Narrow w) (active : Active w X age s xs c) (young : age < w.n)
    (legal : Legal w.n xs e) (covered : Covered X e) :
    Staged w X age (applyEdit xs e) c (stage w s e) := by
  cases e with
  | put i => exact put_ok world narrow active young legal covered
  | del k =>
    obtain ⟨i, mem, rfl⟩ := List.mem_map.mp legal
    rw [stage,active.slots.get active.valid mem]
    exact del_ok world narrow active young mem

end Interval.Live
