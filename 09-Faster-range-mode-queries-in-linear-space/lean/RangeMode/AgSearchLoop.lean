module

public import RangeMode.AgSearchBench

@[expose] public section

namespace RangeMode.AG
open RAM Machine

namespace Monitor.Task

variable {q : Program} {c : Nat}

theorem initial (i : Task q c) : i.current 0=Positions.key i.A := by
  funext k; unfold current paint
  split
  · rename_i hk
    exact (candidate_zero ..).trans (beyond_list (xs:=i.A) hk.1).symm
  rfl

theorem advance {I : Type} {e : Env I} {d h j w : I → Nat} {m : I → Tape}
    (hr : Region e d d h) (hw : ∀ i, w i=(e.a i).w)
    (hm : ∀ i, e.m i=paint (m i) (d i) (h i) (candidate (w i) (h i) (j i))) :
    Act e (fun i => paint (m i) (d i) (h i) (candidate (w i) (h i) (j i+1)))
      (fun i => steps (h i) (h i)) := by
  apply (hr.increment (j:=j) hw (by intro i k hk; rw [hm,paint_take hk])).congr
  intro i k _
  rw [fill,hm]
  unfold paint; split <;> rfl

theorem increment :
    Act (inside q c) (fun p => p.i.current (p.j+1)) (fun p => steps (kept p.i.n) (kept p.i.n)) := by
  have hr : Region (inside q c) (fun p => p.i.n) (fun p => p.i.n) (fun p => kept p.i.n) :=
    ⟨innerRoom,fun _ => Nat.zero_le _,fun _ => Nat.le_refl _,fun p =>
      Nat.le_of_lt p.i.offEnd,nKnown,hKnown⟩
  dsimp only [current,trialImage]
  exact advance (I:=Point q c) (e:=inside q c) (d:=fun p => p.i.n) (h:=fun p => kept p.i.n)
    (m:=fun p => Positions.key p.i.A) (j:=Visit.j) (w:=fun p => words 20 p.i.n)
    hr (fun _ => rfl) (fun p => by change p.i.current p.j=_; unfold current trialImage; rfl)

def unitWork (q : Program) (c n : Nat) :=
  testCost q (kept n) (c*parameter n) n + steps (kept n) (kept n)

def cycleCost (i : Task q c) := (i.first+1)*(unitWork q c i.n+1)

def doneMem (i : Task q c) := i.current i.first

theorem search (hc : 0<c) :
    Act (loopEnv q c) doneMem cycleCost := by
  refine Act.untilTest (n:=first) (t:=fun i => unitWork q c i.n) (v:=current)
    (room.pull ((start q c).next_refines t)) ?_ ?_ ?_
  · intro i; rw [initial]; exact EqTo.refl _ _
  · exact (checker.verify.congr (fun p => p.i.stop hc p.j p.le)).mono
      (fun _ => Nat.le_add_right ..)
  exact increment.mono (fun _ => Nat.le_add_left ..)

def lastMem (i : Task q c) :=
  paint i.doneMem 0 (kept i.n) (trialImage i.n i.first)

theorem last_header {v : Task q c → Tape} :
    Know (((loopEnv q c).replace v).bare) (fun i => kept i.n) :=
  (Know.lit 16384 (e:=((loopEnv q c).replace v).bare) (fun i =>
    Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ i.pos) i.valid.1.header)).mul
      (Know.reg _ 0 (show 0<2 by decide)) (fun i => i.valid.1.header)

theorem slide :
    Act ((loopEnv q c).replace doneMem) lastMem (fun i => kept i.n) := by
  have hr : Region ((loopEnv q c).replace doneMem) (fun _ => 0)
      (fun _ => 0) (fun i => kept i.n) :=
    ⟨(room.pull ((start q c).next_refines t)).replace _,
      fun _ => Nat.le_refl _,fun _ => Nat.le_refl _,
      fun i => Nat.le_trans (Nat.add_le_add_right (Nat.zero_le _) _) (Nat.le_of_lt i.offEnd),
      Know.zero _,last_header⟩
  exact hr.slide (a:=n) (v:=fun i => trialImage i.n i.first)
    (Know.reg _ 0 (show 0<2 by decide)) (fun _ => Nat.zero_le _)
    (fun i => Nat.le_of_lt i.offEnd) (fun _ _ hi => paint_take hi)

def bill (q : Program) (c n : Nat) :=
  2*n+(limit n*(unitWork q c n+1)+kept n)

theorem program (hc : 0<c) :
    Act (start q c) lastMem (fun i => bill q c i.n) := by
  apply (clock.mono (fun _ => Nat.le_add_right ..)).act
  apply ((search hc).seq slide).mono
  intro i
  exact Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ i.bound) _)
    (Nat.le_add_left ..)

end Monitor.Task

end RangeMode.AG
