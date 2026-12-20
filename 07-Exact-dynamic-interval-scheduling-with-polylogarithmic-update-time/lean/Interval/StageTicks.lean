module

public import Interval.PopTicks
public import Interval.InsertMeasure

@[expose] public section

namespace Interval.Direct.Meter
open OrderedKeys (Tree Token Slots finish)
variable {τ : Domain}

/-- Reserve a small part of the charge until the final lookup. -/
def Paid (w : Params) (v : Transaction τ) (r : Costed (Transaction τ)) : Prop :=
  r.value = v ∧ r.ticks + 16 * line w ≤ tariff w * v.work

def finishStage (w : Params) (t : Tree τ) (slots : Slots τ)
    (xs : Pool τ.T) (v : Costed (Update τ)) (fixed ticks : Nat) :
    Costed (Transaction τ) :=
  let u := carry w t 0 xs v.value.frames
  ⟨⟨⟨t,u.value.frames,slots⟩,fixed+v.value.work+u.value.work⟩,ticks+v.ticks+u.ticks⟩

def putPrice (w : Params) (x : Token τ) (t : Tree τ) (a : Path) (k : Nat) : Nat :=
  3+line w+t.insertTicks x+a.length+k

def put (w : Params) (s : Core τ) (i : Job τ.T) : Costed (Transaction τ) :=
  let g := s.tree.insert (finish i)
  let a := path (finish i) s.tree
  let v := reframe w a g.tree s.frames
  finishStage w g.tree (s.slots.set (some i) w.w i.key) [i] v (2+g.moved.length)
    (putPrice w (finish i) s.tree a g.moved.length)

def del (w : Params) (s : Core τ) (i : Job τ.T) : Costed (Transaction τ) :=
  finishStage w s.tree (s.slots.set none w.w i.key) [] (pop w s.tree i s.frames) 2
    (3+2*line w)

def stage (w : Params) (s : Core τ) : Edit τ.T → Costed (Transaction τ)
  | .put i => put w s i
  | .del k =>
    match s.slots.read w.w k with
    | none => ⟨⟨s,1⟩,1+line w⟩
    | some i => del w s i

variable {X : Times τ} {w : Params} {t : Tree τ} {s : Core τ}
  {age c : Nat} {xs p : Pool τ.T} {i : Job τ.T} {e : Edit τ.T}

theorem finish_ok {fixed ticks : Nat} {v : Update τ} {v' : Costed (Update τ)}
    {slots : Slots τ} (world : World w X)
    (ch : Chain X t age v.frames p c) (fit : Fits X t (xs++p))
    (prior : Accounts w v v.work v') (price : ticks+16*line w ≤ tariff w*fixed) :
    Paid w (Direct.finishStage w t slots xs v fixed) (finishStage w t slots xs v' fixed ticks) := by
  obtain ⟨eq,pay⟩ := prior
  obtain ⟨eu,cu⟩ := carry_ok 0 world ch fit
  simp only [Paid,finishStage,Direct.finishStage,eq,eu,true_and,Nat.mul_add]
  omega

theorem put_price {x : Token τ} (bal : t.balanced) (short : t.height ≤ height w.w)
    (small : (t.insert x).tree.height ≤ height w.w) :
    putPrice w x t (path x t) (t.insert x).moved.length + 16*line w ≤
      tariff w * (2+(t.insert x).moved.length) := by
  have ht := Tree.insert_le bal short small
  have len := (path_changes x t).length
  let k := (t.insert x).moved.length
  have enough : 16*(height w.w+1)+1 ≤ tariff w := by unfold height tariff line; omega
  have cover := Nat.mul_le_mul_right k enough
  rw [Nat.add_mul,Nat.one_mul] at cover
  rw [Nat.mul_add,Nat.mul_one] at ht
  rw [Nat.mul_add]
  have p : 3+line w+1+height w.w+16*(height w.w+1)+height w.w+16*line w ≤
      tariff w*2 := by unfold height tariff line; omega
  unfold putPrice
  unfold k at cover
  omega

theorem put_ok (world : World w X) (active : Active w X age s xs c) (young : age < w.n)
    (legal : Legal w.n xs (.put i)) (known : Known X i) :
    Paid w (Direct.put w s i) (put w s i) := by
  obtain ⟨p,old,chain,perm,_⟩ := active.ledger
  have short := active.short (Nat.le_of_lt young)
  let g := s.tree.insert (finish i)
  have good := Tree.insert_good (finish i) active.balanced chain.zone.axis.order
  have sz : g.tree.size ≤ w.n+(age+1) := by
    have le := active.size
    rw [show g.tree.size = s.tree.size+1 from good.size]; omega
  have small := short_tree w good.shape (by change g.tree.size ≤ _; omega)
  have updated := chain.zone.grow known good
  have plan := path_changes (finish i) s.tree
  obtain ⟨_,_,base,_⟩ := Direct.reframe_ok world plan updated chain short small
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
  exact finish_ok world base (fit.perm pm.symm) (reframe_ok world plan updated chain short small)
    (put_price active.balanced short small)

theorem del_ok (world : World w X) (active : Active w X age s xs c) (young : age < w.n)
    (mem : i ∈ xs) : Paid w (Direct.del w s i) (del w s i) := by
  obtain ⟨p,old,chain,perm,_⟩ := active.ledger
  have short := active.short (Nat.le_of_lt young)
  have keys : Unique p := (perm.symm.map _).nodup active.valid.1
  have exc := unique_removal keys (perm.symm.subset mem)
  have after := chain.zone.remove exc
  obtain ⟨_,_,base,_⟩ := Direct.pop_ok world short chain exc
  have live : Valid w.n (without xs i.key) :=
    valid_edit (e := .del i.key) active.valid (List.mem_map.mpr ⟨i,mem,rfl⟩)
  have pm : ([] ++ without p i.key).Perm (without xs i.key) := without_perm _ perm
  have fit : Fits X s.tree (without p i.key) :=
    ⟨(pm.symm.map _).nodup live.1,after.seen,fun _ m => after.root_in m⟩
  exact finish_ok (xs := []) world base fit (pop_ok world short chain exc)
    (show 3+2*line w+16*line w ≤ tariff w*2 by unfold tariff line; omega)

theorem stage_ok (world : World w X) (active : Active w X age s xs c) (young : age < w.n)
    (legal : Legal w.n xs e) (covered : Covered X e) :
    Paid w (Direct.stage w s e) (stage w s e) := by
  cases e with
  | put => exact put_ok world active young legal covered
  | del k =>
    obtain ⟨i, mem, rfl⟩ := List.mem_map.mp legal
    rw [stage,Direct.stage,active.slots.get active.valid mem]
    exact del_ok world active young mem

end Interval.Direct.Meter
