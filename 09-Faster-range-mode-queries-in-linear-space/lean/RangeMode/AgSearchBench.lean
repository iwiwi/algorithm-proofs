module

public import RangeMode.AgSearchClock

@[expose] public section

namespace RangeMode.AG
open RAM Machine

namespace Monitor.Task

abbrev Point (q : Program) (c : Nat) := Visit (Task.first (q:=q) (c:=c))

variable {q : Program} {c : Nat}

def current (i : Task q c) (j : Nat) :=
  paint (Positions.key i.A) i.n (kept i.n) (trialImage i.n j)

def loopEnv (q : Program) (c : Nat) := (start q c).next t
def inside (q : Program) (c : Nat) := (loopEnv q c).visit first current
def exposed (q : Program) (c : Nat) := (inside q c).showing (fun p => p.i.fence)

theorem innerRoom : Room (inside q c) :=
  ⟨fun p => room.width p.i,fun _ => Nat.le_refl _,fun p => room.high p.i⟩

theorem offEnd (i : Task q c) : i.fence<i.capacity := by have := i.room_for; omega

theorem exposedRoom : Room (exposed q c) :=
  innerRoom.showing (fun p => Nat.le_of_lt p.i.offEnd)

theorem nKnown {v : Point q c → Nat} :
    Know ((inside q c).showing v) (fun p => p.i.n) :=
  Know.reg ((inside q c).showing v) 0 (by change 0<2; decide)

theorem hKnown {v : Point q c → Nat} :
    Know ((inside q c).showing v) (fun p => kept p.i.n) :=
  (Know.lit 16384 (e:=(inside q c).showing v) (fun p =>
    Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ p.i.pos) p.i.valid.1.header)).mul nKnown
      (fun p => p.i.valid.1.header)

theorem fenceKnown :
    Know (exposed q c) (fun p => p.i.fence) :=
  nKnown.add hKnown (fun p => Nat.lt_trans p.i.offEnd p.i.fits)

theorem holds (i : Task q c) (j k : Nat) (hk : i.fence≤k) : i.current j k=0 := by
  unfold current
  unfold fence at hk
  rw [paint,ite_eq_right (by omega)]
  exact beyond_list (xs:=i.A) (Nat.le_trans (Nat.le_add_right i.n _) hk)

theorem blankZone : Zone (inside q c) (fun p => p.i.fence) (fun p => p.i.fence)
    (fun p => p.i.fence+1) (fun p => simSpace q p.i.u) := by
  refine ⟨innerRoom,fenceKnown,fenceKnown.add exposedRoom.one ?_,fun _ => Nat.zero_le _,
    fun _ => Nat.le_refl _,fun _ => Nat.lt_succ_self _,fun p => p.i.room_for,?_⟩
  · exact fun p => Nat.lt_of_le_of_lt p.i.offEnd p.i.fits
  intro p k _
  exact p.i.holds p.j _ (by omega)

theorem tKnown : Know (exposed q c) (fun p => p.i.t) := by
  apply (Know.reg (exposed q c) 1 (by change 1<2; decide)).congr
  intro p
  change put (input [p.i.n]) 1 p.i.t 1=p.i.t
  rw [put,ite_eq_left rfl]

theorem okLimits : Limits (exposed q c) q (fun p => kept p.i.n) (fun p => p.i.u)
    (fun p => words 20 p.i.n) := by
  have hx : Word (exposed q c) (fun p => 1+extent q+p.i.u) := by
    intro p
    have ht := p.i.room_for
    unfold simSpace stateSize at ht
    exact Nat.lt_trans (show 1+extent q+p.i.u<p.i.capacity by omega) p.i.fits
  exact ⟨exposedRoom,fun _ => rfl,hKnown,hKnown.add
    (tKnown) (hx.le (fun _ => Nat.le_add_left ..)),hx⟩

theorem array : RandomList (exposed q c) (fun p => p.i.A) := by
  refine ⟨nKnown,⟨?_⟩⟩
  intro J g f j hf hj hi
  have hh (i : J) : j i<(exposed q c).seen (f i) :=
    Nat.lt_of_lt_of_le (hi i) (Nat.le_add_right ..)
  apply ((exposedRoom.pull hf).load hj (fun i => Nat.lt_of_lt_of_le (hh i) (hf.seen i))).congr
  intro i
  exact (hf.mem i _ (hh i)).trans (paint_prefix (Nat.le_refl _) _ (hi i))

theorem checker : Bench (inside q c) q (fun p => p.i.A)
    (fun p => trialImage p.i.n p.j) (fun p => kept p.i.n) (fun p => p.i.t)
    (fun p => p.i.fence) := by
  have hf : Buffer (exposed q c) (fun p => p.i.n) (fun p => kept p.i.n)
      (fun p => trialImage p.i.n p.j) :=
    ⟨exposedRoom,nKnown,fun _ => Nat.le_refl _,fun _ _ hi => paint_take hi⟩
  have hh : Access (exposed q c) (fun p => kept p.i.n)
      (fun p => trialImage p.i.n p.j) (fun _ => 0) :=
    ⟨fun hu hk hi => (hf.pull hu).get hk hi⟩
  refine ⟨⟨okLimits,tKnown,array,?_,
    hh.padded hKnown (fun _ => candidate_pad _ _ _),fun _ => candidate_pad _ _ _⟩,
    blankZone,fun p => p.i.holds _ _ (Nat.le_refl _)⟩
  exact fun p => Nat.lt_of_le_of_lt (Nat.le_add_right p.i.n _) (Nat.lt_trans p.i.offEnd p.i.fits)

end Monitor.Task

end RangeMode.AG
