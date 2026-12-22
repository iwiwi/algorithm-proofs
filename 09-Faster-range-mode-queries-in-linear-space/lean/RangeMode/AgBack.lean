module

public import RangeMode.AgWriteDir

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin Sweep

def bandImage (a : Band.Params) (A : List Nat) : Mem :=
  let b := a.board
  Thin.append b.p.p.d (b.p.p.keyMem A)
    (Thin.append (b.jumps A.length) (Four.writeRows b.Q b.pages b.p.a.b.p.t (b.p.P A))
      (b.f.write A))

theorem band_agree (a : Band.Params) (A : List Nat) :
    Agrees (Fine.cells a.board A) (bandImage a A) (Fine.read (Fine.data a.board A)) :=
  fun i hi => (Fine.reads _ _ i hi).symm

theorem band_size (a : Band.Params) (A : List Nat) :
    Fine.cells a.board A=(Fine.data a.board A).size :=
  by rw [Fine.data,Fine.saveArray,Array.size_ofFn]

theorem fields0 (A : List Nat) (a : Band.Params) : fields A a 0=a.q := rfl
theorem fields1 (A : List Nat) (a : Band.Params) : fields A a 1=a.b := rfl
theorem fields2 (A : List Nat) (a : Band.Params) : fields A a 2=a.r := rfl
theorem fields3 (A : List Nat) (a : Band.Params) : fields A a 3=a.v := rfl
theorem fields4 (A : List Nat) (a : Band.Params) :
    fields A a 4=(Fine.data a.board A).size := rfl

namespace Front

def bound (i : Front) := Concrete.cap i.n
def gap (i : Front) := i.bound+4
def start (i : Front) := imageBase i.n
def space (i : Front) := 2^63*i.n
def digits (i : Front) := fields i.A i.a
def offset (i : Front) := (Fine.data i.a.board i.A).size
def rows (i : Front) := bandImage i.a i.A
def back := env.more 4 digits
def base := back.showing bound

theorem known : Tuple env 4 digits clock := by
  intro j hj
  have : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  rcases this with h|h|h|h <;> subst j
  · exact qKnown.congr (fun i => (fields0 i.A i.a).symm)
  · exact bKnown.congr (fun i => (fields1 i.A i.a).symm)
  · exact rKnown.congr (fun i => (fields2 i.A i.a).symm)
  exact vKnown.congr (fun i => (fields3 i.A i.a).symm)

theorem backRoom : Room back := room.pull (env.more_refines _ _)

theorem baseRoom : Room base := backRoom.showing (fun i => i.cap_long)

theorem prefixLength : Know base (fun i => i.n) := by
  have hk : Know base (fun i => 12*i.n) :=
    (Know.reg (env.showing bound) 0 (by decide)).more 4 digits
  exact (hk.div (Know.lit _ (show Word base _ from literal 12 (by decide)))).congr
    (fun i => Nat.mul_div_cancel_left i.n (by decide : 0<12))

theorem timing : Timing base (fun i => i.a) :=
  ⟨⟨baseRoom,fun i => word i.link,
    (Know.field (env.showing bound) 4 digits (j:=0) (by decide)).congr (fun i => fields0 i.A i.a),
    (Know.field (env.showing bound) 4 digits (j:=1) (by decide)).congr (fun i => fields1 i.A i.a),
    (Know.field (env.showing bound) 4 digits (j:=2) (by decide)).congr (fun i => fields2 i.A i.a),
    (Know.field (env.showing bound) 4 digits (j:=3) (by decide)).congr (fun i => fields3 i.A i.a)⟩,
    Bulk.standard,fun i => i.link.schedule.core⟩

theorem knownBound : Know base bound :=
  prefixLength.constantMul _ (fun i => Concrete.cap_fits i.pos)

theorem fieldKnown (j : Nat) (hj : j≤5) : Know base (fun i => i.bound+j) :=
  knownBound.add (timing.lit _ (by omega)) (fun i => by
    apply Nat.lt_of_lt_of_le _ (Nat.le_of_lt (kept_fits i.link))
    have : 0<i.n := i.pos
    dsimp only [bound,kept,Concrete.cap]; omega)

theorem available : Zone back bound gap start (fun i => 2*i.offset+i.space) := by
  refine ⟨backRoom,fieldKnown 4 (by decide),fieldKnown 5 (by decide),fun _ => Nat.zero_le _,
    fun _ => Nat.le_add_right ..,fun _ => Nat.lt_succ_self _,?_,?_⟩
  · intro i
    have hx : i.start+2*i.offset≤kept i.n := fitsImage i.link
    have hn : 0<i.n := i.pos
    change i.start+_ < reserveFactor*i.n
    have hy := Nat.mul_lt_mul_of_pos_right (show 16384+2^63<reserveFactor by decide) hn
    rw [Nat.add_mul] at hy; unfold kept at hx; unfold space; omega
  intro i j _
  exact i.blank _ (Nat.le_trans (Nat.le_add_right ..) (Nat.le_add_right ..))

end Front

end RangeMode.AG
