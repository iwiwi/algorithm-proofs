module
public import Two.Frontier.StartParts
public import Two.Frontier.StartScan

@[expose] public section
namespace Two.Machine
open Cell

def growCost (c : Zone) := 1+3*((c.h+1)*c.jobs.length)

theorem growCost.base (c : Zone) : firstCost c≤growCost c := by
  have : c.jobs.length≤(c.h+1)*c.jobs.length := Nat.le_mul_of_pos_left c.jobs.length (Nat.succ_pos c.h)
  unfold firstCost growCost
  omega

theorem growCost.branch {c : Zone} (u : 0<c.h) (g : c.jobs≠[]) :
    firstCost c + growCost (c.kid false)+growCost (c.kid true) ≤ growCost c := by
  have h := List.length_pos_iff.mpr g
  unfold firstCost growCost
  rw [Zone.height u,Zone.height u,Nat.succ_mul c.h]
  have e : c.jobs.length=(c.kid true).jobs.length+(c.kid false).jobs.length := by
    rw [Zone.split u,List.length_append]
  rw [e,Nat.mul_add c.h]
  omega

structure StartTask where
  c : Zone
  ok : c.Ok

namespace StartTask

def ctx : Context StartTask where
  input a := fields a.c
  size a := dimension a.c
  ample a := Nat.le_trans a.ok.large.two (by unfold dimension; omega)

def more (a : StartTask) := a.c.jobs≠[] ∧ 0<a.c.h
def nav : Nav 0 ctx StartTask.c :=
  ⟨StartTask.ok,Poly.size ctx,Fast.input ctx⟩

def child (b : Bool) (a : Subtype more) : StartTask :=
  ⟨a.val.c.kid b,a.val.ok.child a.property.2 b⟩

theorem size (b : Bool) (a : Subtype more) :
    ctx.size (child b a)=ctx.size a.val := dimension_child ..

def solve :
    Work 2 ctx (fun a => growCost a.c) (fun a => seedlings a.c) := by
  have y : Test 1 ctx more :=
    (nav.vacant.neg.and (nav.terminal.neg.raiseTo 1)).iff (fun _ => and_congr_right_iff.mpr
      fun _ => Nat.pos_iff_ne_zero.symm)
  apply Work.fork (y.raiseTo 2) (child false) (child true) (size false) (size true)
    (fun a => firstCost a.val.c) (fun a => growCost.branch a.property.2 a.property.1)
  · have z := nav.atCtx (Access.reject ctx more)
    apply (z.vacant.raiseTo 2).choose
    · intro J E e r h; exact (((z.atCtx r).empty h).raiseTo 2).weaken (fun _ => Nat.le_add_right 1 _)
    intro J E e r h
    have b (j : J) : (e j).val.c.h=0 :=
      Nat.eq_zero_of_not_pos (fun u => (e j).property ⟨h j,u⟩)
    exact ((z.atCtx r).leaf h b).weaken (fun _ => growCost.base _)
  · have z := nav.atCtx (Access.keep ctx more)
    exact (z.raiseTo 1).sendInitial (fun i => i.property.2)
  · have z := nav.atCtx (Access.keep ctx more)
    exact (z.atCtx (Access.plus _ _)).branch (fun i => i.property.1)
      (fun i => i.property.2) (Fast.last _ _)

end StartTask

def Nav.grow {I : Type} {D : Context I} {c : I → Zone}
    (v : Nav 2 D c) : Work 3 D (fun i => firstCost (c i)) (fun i => seedlings (c i)) := by
  have h := StartTask.solve.fromContext (fun i => ⟨c i,v.ok i⟩) (v.read.raiseTo 2) v.width
  apply h.spend (r:=1)
  apply Budget.enough (((Poly.fixed D 3).mul (v.small.add (.const D 1))).add (.const D 1))
  intro i
  change growCost (c i) ≤ (3*((c i).h+1)+1)*firstCost (c i)
  unfold growCost firstCost
  rw [Nat.add_mul (3*((c i).h+1)),Nat.mul_succ,Nat.one_mul,Nat.mul_assoc]
  omega

end Two.Machine
