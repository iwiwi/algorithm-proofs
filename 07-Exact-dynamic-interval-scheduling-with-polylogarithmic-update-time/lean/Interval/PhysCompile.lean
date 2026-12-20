module

public import Interval.PhysReading

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Width
variable {τ : Domain}

namespace Phys

abbrev Update (τ : Domain) := Op τ (Packet (Two τ))

def blankPair (τ : Domain) : Two τ := ⟨.flat none,.flat none⟩
def initial (base : Ptr τ) : Sources τ := ⟨blankPair τ,base⟩
def idle (h : Heap τ) : Update τ := .same h ⟨blankPair τ,0⟩

def compiling (h : Heap τ) (s : Sources τ) (b : Proc (Batch τ)) : Update τ :=
  let m := planning b.value.leaves b.value.leaves b.value.actions
  let r := assembling h m.value.plan s
  ⟨r.mem,⟨r.value,1+2*m.value.ticks+r.code.time⟩,
    call (b.code ⋄ .hold b.value.leaves m.code ⋄ .hold m.value.ticks r.code)⟩

structure Updated (B d : Nat) (h : Heap τ) (v : Update τ) (e : Proc (Patch τ)) : Prop where
  grow : Grows B h v.mem (3*e.value.heap)
  root : TwoRep v.mem v.value.out e.value.page
  data : Data d e.value.page
  heap : v.value.heap = e.value.heap
  code : v.code = e.code

variable {h g : Heap τ} {B d i j : Nat} {p : Sources τ} {s : Input τ}
  {r : Ptr τ} {t : Rope τ}

theorem initial_ok (a : NamesR h r t) : SourcesRep h (initial r) (newInput t) :=
  ⟨⟨.flat _,.flat _⟩,a⟩

theorem idle_ok (ok : Clean B h) (d : Nat) :
    Updated B d h (idle h) (Eval.now (skip τ)) :=
  ⟨ok.id _,⟨.flat _,.flat _⟩,Data.blank ..,rfl,rfl⟩

theorem compiling_ok (ok : Clean B h) (le : d ≤ B)
    (a : SourcesRep h p s) (x : Width.Source d s) (b : Proc (Batch τ))
    (ready : ReadyList d b.value.actions) :
    Updated B d h (compiling h p b) (Eval.compiling s b) := by
  let m := planning b.value.leaves b.value.leaves b.value.actions
  have pm : Program d m.value.plan := by
    dsimp only [m]
    rw [(planning_ok _ _ _ (Nat.le_refl b.value.leaves)).1.eq]
    exact (ready.gather _ _).1
  have z := assembling_ok ok le a x pm
  exact ⟨z.grow.le (Nat.mul_le_mul_left _ (Nat.le_add_left ..)),z.root,z.page,
    congrArg (fun c : Trace => 1+2*m.value.ticks+c.time) z.code,
    congrArg (fun c => call (b.code ⋄ .hold b.value.leaves m.code ⋄ .hold m.value.ticks c)) z.code⟩

def repairing (h : Heap τ) (w : Params) (x : Point τ) (f : Decider τ) (p : Sources τ) :=
  compiling h p (commands f (fuel w) .bot x [])

theorem repairing_ok (ok : Clean B h) (le : d ≤ B)
    (a : SourcesRep h p s) (x : Width.Source d s) (w : Params) (y : Point τ)
    {f : Decider τ} {test : DecideAt τ} {ticks : Tick.Price τ}
    (run : Decides f test ticks) (checks : Tests d test) :
    Updated B d h (repairing h w y f p) (Eval.repairing w y f s) := by
  apply compiling_ok ok le a x
  rw [(commands_ok run (fuel w) .bot y []).1.eq]
  exact checks.emit (x:=.bot) _ _ True.intro _ (ReadyList.nil _)

variable {l q : Window τ} {u v : Face τ} {m : Two τ} {old : Table τ}

def make (h : Heap τ) (w : Params) (x : Point τ) (base : Ptr τ)
    (a b : Window τ) (yes : Bool) : Update τ :=
  if yes then repairing h w x (combining h a b) (initial base) else idle h

def change (h : Heap τ) (w : Params) (x : Point τ) (m : Two τ) (base : Ptr τ)
    (a b : Window τ) (y : Point τ) (yes : Bool) : Update τ :=
  if yes then repairing h w x (changing h m.full y (combining h a b)) ⟨m,base⟩
  else idle h

def copying (g h : Heap τ) (m : Two τ) (base : Ptr τ) : Update τ :=
  if (sample g m.full).isSome then
    compiling h (initial base) (sending g .bot (g.length+1) m.mask [])
  else idle h

theorem make_ok (ok : Clean B h) (le : i+j ≤ B)
    (base : NamesR h r t) (small : Width.Page (i+j) t)
    (a : WindowRep h l u) (b : WindowRep h q v) (c : Width.View i u) (d : Width.View j v)
    (w : Params) (x : Point τ) (yes : Bool) :
    Updated B (i+j) h (make h w x r l q yes) (Eval.make w x t u v yes) := by
  simp only [make,Eval.make,combining_eq ok.order a b]
  split
  · exact repairing_ok ok le (initial_ok base) small.fresh w x
      (Eval.combining_ok u v) (c.join d)
  · exact idle_ok ok _

theorem change_ok (ok : Clean B h) (le : i+j ≤ B)
    (prior : TwoRep h m old) (data : Data (i+j) old)
    (base : NamesR h r t) (small : Width.Page (i+j) t)
    (a : WindowRep h l u) (b : WindowRep h q v) (c : Width.View i u) (d : Width.View j v)
    (w : Params) (x : Point τ) {y : Point τ} (key : Center y) (yes : Bool) :
    Updated B (i+j) h (change h w x m r l q y yes) (Eval.change w x old t u v y yes) := by
  simp only [change,Eval.change,combining_eq ok.order a b,changing_eq ok.order prior.full]
  split
  · exact repairing_ok ok le (show SourcesRep h ⟨m,r⟩ ⟨old,t⟩ from ⟨prior,base⟩)
      ⟨data,small⟩ w x (Eval.changing_ok (Eval.combining_ok u v) old.full y)
      ((c.join d).edit data.full key)
  · exact idle_ok ok _

theorem copying_ok (ord : RAM.Ordered g) (ok : Clean B h) (le : d ≤ B)
    (prior : TwoRep g m old) (data : Data d old)
    (base : NamesR h r t) (small : Width.Page d t) :
    Updated B d h (copying g h m r) (Eval.copying old t) := by
  simp only [copying,Eval.copying,sample_eq prior.full,
    sending_eq ord prior.mask (ample prior.mask)]
  split
  · apply compiling_ok ok le (initial_ok base) small.fresh
    rw [(sending_ok .bot old.mask []).1.eq]
    exact data.mask.send (x:=.bot) True.intro (ReadyList.nil _)
  · exact idle_ok ok _

end Phys
end Interval.Live
