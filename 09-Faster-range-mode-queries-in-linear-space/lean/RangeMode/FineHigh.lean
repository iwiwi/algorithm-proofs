module

public import RangeMode.FineResult

@[expose] public section

namespace RangeMode.Fine
open RAM Machine Machine.Cmd Fringe Concrete

open Thin Ladder Sweep
abbrev Data := Array Int

def read (x : Data) : Mem := fun i => x[i]?.getD 0
def saveArray (n : Nat) (m : Mem) := Array.ofFn (fun i : Fin n => m i)

theorem reads (n : Nat) (m : Mem) : Agrees n (read (saveArray n m)) m := by
  intro i hi
  rw [read,Array.getElem?_eq_getElem (by simp [saveArray,hi])]
  simp [saveArray]

def cells (s : Band.Board) (A : List Nat) :=
  s.p.p.d+(s.jumps A.length+s.f.volume A)

def data (s : Band.Board) (A : List Nat) : Data :=
  saveArray (cells s A)
    (Thin.append s.p.p.d (s.p.p.keyMem A)
      (Thin.append (s.jumps A.length) (Four.writeRows s.Q s.pages s.p.a.b.p.t (s.p.P A))
        (s.f.write A)))

def call (s : Band.Board) (n : Nat) (x : Data) (i j : Nat) : Work Best :=
  let m := read x
  let y := view m s.p.p.d
  let P := Four.get s.p.p.d s.Q s.pages s.p.a.b.p.t y
  Work.charge 128 (s.f.choose P (s.p.p.keyRead m) (view y (s.jumps n)) i j)

theorem call_ok {s : Band.Board} {A : List Nat} {i j : Nat}
    (hn : A.length<s.Q*s.B) (hij : i≤j) (hj : j<s.Q)
    (hh : s.z.F≤peak A (i*s.B) (j*s.B)) :
    let v := call s A.length (data s A) i j
    Opt A (i*s.B) (j*s.B) v.val ∧ v.time≤s.time := by
  have hm : Agrees (s.p.p.d+(s.jumps A.length+s.f.volume A)) (read (data s A))
      (Thin.append s.p.p.d (s.p.p.keyMem A)
        (Thin.append (s.jumps A.length) (Four.writeRows s.Q s.pages s.p.a.b.p.t (s.p.P A))
          (s.f.write A))) := reads _ _
  have hx : Four.get s.p.p.d s.Q s.pages s.p.a.b.p.t
      (view (read (data s A)) s.p.p.d) = s.p.P A :=
    Four.get_eq (Base.rows (p:=s.p.p) (A:=A) hn) s.cells (s.p.p.extent A)
      (left_part (right_part hm))
  have hu := Nat.lt_of_lt_of_le hn (Nat.le_trans s.fine (Nat.mul_le_mul_left _ hh))
  obtain ⟨ho,ht⟩ := Band.Stack.choose_ok hn hij hj (right_part (right_part hm)) hu
  simp only [call,Base.key_read (left_part hm),hx,Work.charge]
  exact ⟨ho,by unfold Band.Board.time Band.Board.cost Band.Board.choiceTime; omega⟩

theorem extent {c : Bulk.Core} {a : Band.Params} {A : List Nat}
    (h : Linked c A.length a) :
    (data a.board A).size+a.board.header+12*A.length+1≤5830*A.length := by
  have ht := h.space
  have hp := h.clock.pos
  have hs := a.space A
  unfold Band.Board.words Band.Board.body at hs
  rw [data,saveArray,Array.size_ofFn,cells]
  omega

end RangeMode.Fine
