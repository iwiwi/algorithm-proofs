module
public import Two.Frontier.Zone

@[expose] public section
namespace Two
open Keys

/-- In addition to a point edit, a new request can enter from a parent.
The request alone can touch this vertex and stops here. -/
structure Motion where
  old : Zone
  now : Tape
  point : Signal
  addr : Int
  flag : Bool

namespace Motion

def fresh (w : Motion) : Zone := {w.old with t := w.now, p := w.point}
def hit (w : Motion) := w.old.z ≤ w.addr ∧ w.addr < w.old.z+2^w.old.h
instance (w : Motion) : Decidable w.hit := by unfold hit; infer_instance
def n (w : Motion) : Nat := if w.hit then 1 else 0
def propagate (w : Motion) := decide w.hit
def kid (w : Motion) (b : Bool) : Motion :=
  ⟨w.old.kid b,w.now,w.fresh.lower b,w.addr,w.propagate⟩

def mass (w : Motion) :=
  if w.hit then w.old.h+1+w.old.H+(if w.old.h=0 then 0 else w.old.H)
  else if w.flag then (if w.old.h=0 then w.old.H+1 else 1) else 0

structure Ok (w : Motion) : Prop where
  valid : w.old.Ok
  ready : w.fresh.Ok
  edit : w.old.t.Edits w.now (Keys.one w.addr)
  hold : ¬w.hit → w.flag=false → w.old.p=w.point

variable {w : Motion}

theorem bound (w : Motion) : w.n ≤ 1 := by unfold n; split <;> omega
theorem missed : w.n=0 ↔ ¬w.hit := by simp [n]
theorem low (w : Motion) : w.n ≤ w.mass := by
  unfold n mass
  split
  · omega
  exact Nat.zero_le _

/-- Only a local edit can incur a loss in an ordinary map. -/
theorem funded (w : Motion) : w.n * w.old.H ≤ w.mass := by
  unfold n mass
  split <;> simp <;> omega

theorem still (w : Motion) : w.mass=0 ↔ ¬w.hit ∧ w.flag=false := by
  by_cases e : w.hit <;> cases f : w.flag <;> simp [mass,e,f] <;> split <;> omega

theorem wide (w : Motion) (h : w.old.h=0) : w.mass=0 ∨ w.old.H ≤ w.mass := by
  simp only [mass,h,ite_true]
  split <;> try split
  all_goals omega

theorem Ok.idle (v : w.Ok) (q : ¬ w.hit) : w.old.jobs = w.fresh.jobs :=
  Tape.fixed _ v.edit q

theorem Ok.same (v : w.Ok) (q : w.n=0) : w.fresh.jobs = w.old.jobs :=
  (v.idle (missed.mp q)).symm

theorem Ok.equal (v : w.Ok) (h : w.mass=0) :
    w.old.jobs=w.fresh.jobs ∧ w.old.p=w.point :=
  ⟨v.idle ((w.still).mp h).1,v.hold ((w.still).mp h).1 ((w.still).mp h).2⟩

theorem bySide (u : 0<w.old.h) :
    ((w.kid false).hit ↔ w.hit ∧ w.addr < w.old.z + 2^(w.old.h-1)) ∧
    ((w.kid true).hit ↔ w.hit ∧ w.old.z + 2^(w.old.h-1) ≤ w.addr) := by
  have a : 0<(2:Int)^(w.old.h-1) := twoPos _
  have e : 2^w.old.h = (2:Int)^(w.old.h-1)*2 :=
    (congrArg (fun n => (2:Int)^n) (Nat.sub_add_cancel u).symm).trans (Int.pow_succ ..)
  simp only [hit,kid,Zone.kid,Zone.base,offset,ite_true,Bool.false_eq_true,ite_false]
  omega

theorem points (u : 0<w.old.h) : (w.kid false).n+(w.kid true).n=w.n := by
  simp only [n,(bySide u).1,(bySide u).2]
  by_cases e : w.hit
  · by_cases q : w.addr < w.old.z+2^(w.old.h-1)
    · simp [e,q,Int.not_le.mpr q]
    simp [e,q,Int.le_of_not_gt q]
  simp [e]

theorem Ok.child (v : w.Ok) (u : 0<w.old.h) (b : Bool) : (w.kid b).Ok := by
  refine ⟨v.valid.child u b,v.ready.child u b,v.edit,?_⟩
  intro _ m
  change w.propagate=false at m
  simp only [propagate,decide_eq_false_iff_not] at m
  have a : w.old.focus=w.fresh.focus := by
    simp only [Zone.focus,chooseSignal,v.idle m,Zone.tag,ite_true]
    rfl
  have q : ¬(w.kid false).hit := fun h => m (((bySide u).1.mp h).1)
  have y : w.old.subjobs false=w.fresh.subjobs false := Tape.fixed _ v.edit q
  change w.old.lower b=w.fresh.lower b
  rw [Zone.lower,Zone.lower,a,y]; rfl

end Motion
end Two
