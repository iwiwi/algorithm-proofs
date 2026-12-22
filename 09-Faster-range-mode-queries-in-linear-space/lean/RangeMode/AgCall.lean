module

public import RangeMode.AgStack

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin Ladder Fringe Sweep

def stackData (s : Band.Board) (A : List Nat) : Mem :=
  view (view (Fine.read (Fine.data s A)) s.p.p.d) (s.jumps A.length)

theorem stackData_ok (s : Band.Board) (A : List Nat) :
    Agrees (s.f.volume A) (stackData s A) (s.f.write A) :=
  right_part (right_part (Fine.reads _ _))

theorem call_eq {s : Band.Board} {A : List Nat} (hn : A.length<s.Q*s.B) (x y : Nat) :
    (Fine.call s A.length (Fine.data s A) x y).val =
      (s.f.choose (s.p.P A) (s.p.p.key A) (stackData s A) x y).val := by
  have hm : Agrees (s.p.p.d+(s.jumps A.length+s.f.volume A)) (Fine.read (Fine.data s A))
      (Thin.append s.p.p.d (s.p.p.keyMem A)
        (Thin.append (s.jumps A.length) (Four.writeRows s.Q s.pages s.p.a.b.p.t (s.p.P A))
          (s.f.write A))) := Fine.reads _ _
  have hx : Four.get s.p.p.d s.Q s.pages s.p.a.b.p.t
      (view (Fine.read (Fine.data s A)) s.p.p.d) = s.p.P A :=
    Four.get_eq (Base.rows (p:=s.p.p) (A:=A) hn) s.cells (s.p.p.extent A)
      (left_part (right_part hm))
  simp only [Fine.call,Base.key_read (left_part hm),hx,Work.charge,stackData]

variable {I : Type} {e : Env I} {a : I → Band.Params} {A : I → List Nat}
  {l x y n k : I → Nat}

theorem Scalars.jumpSize (h : Scalars e a) (hn : Know e n) :
    Addr e (fun i => (a i).board.jumps (n i)) := by
  have he := h.room
  have hs := hn.capProduct he.three he
  have hc := h.Z.capProduct h.t he
  exact he.one.addr.add (hc.add (h.pages.addr.add (hs.add (hs.add (hs.add hs he) he)
    he) he) he) he

theorem QueryRange.call (h : QueryRange e a A l x y)
    (hn : Know (e.showing l) (fun i => (A i).length)) :
    BestEval e (fun i => (Fine.call (a i).board (A i).length
      (Fine.data (a i).board (A i)) (x i) (y i)).val) (fun i => (a i).B) := by
  have hd : Know (e.showing l) (fun i => (a i).board.p.p.d) :=
    h.scalars.d.congr (fun i => (a i).eq_d.symm)
  have hm : Reader (e.showing l) (fun i => stackData (a i).board (A i)) :=
    (h.indexed.data.view hd).move (h.scalars.jumpSize hn)
  exact (h.stack hm (fun i => stackData_ok (a i).board (A i))).congr
    (fun i => (call_eq (s:=(a i).board) (h.small i) _ _).symm)

end RangeMode.AG
