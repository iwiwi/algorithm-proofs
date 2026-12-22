module

public import RangeMode.FineHigh

@[expose] public section

namespace RangeMode.Fine
open RAM Machine Machine.Cmd Fringe Concrete

theorem segment {M w : Nat} {c : Cmd} {r m u v : Tape} {s : State} {t : Nat}
    (e : Exec M c r m u v t) (hw : M≤2^w)
    (hp : s.pc=0) (hr : Same r m s) (hv : Valid w s) :
    ∃ k out, Finishes c.program w s k out ∧ Within M c.program w s k ∧
      k≤t*c.cost+1 ∧ Same u v out ∧ Valid w out := by
  have atc : At c.program s.pc (c.code s.pc) := by
    rw [hp]; exact (At.here c.program).left
  obtain ⟨a,k,pa,ea,sa,ba⟩ := e.compile hw hr hv atc
  rw [hp] at ea
  have halt := (At.here c.program).right.one
  rw [Cmd.length,←ea] at halt
  have hk := pa.sound
  refine ⟨k+1,a,⟨by omega,hk.1,halt⟩,?_,by omega,sa,pa.valid hv⟩
  intro i hi ins hget
  by_cases ht : i<k
  · exact hk.2 i ht ins hget
  · have he : i=k := by omega
    subst i
    rw [hk.1] at hget
    have : ins=.halt := Option.some.inj (hget.symm.trans halt)
    subst ins; trivial

/-- One explicitly external call. Only the returned key and frequency
are transferred from the integer array to the word machine. -/
def answer (s : Band.Board) (n : Nat) (d : Data) (v : State) : Work Best :=
  if 2*v.reg (user 6)≤v.reg (user 13) then
    Work.charge 12 (call s n d (firstCut s.B (v.reg 1)) (finalCut s.B (v.reg 2)))
  else ⟨⟨v.reg (user 12),v.reg (user 13)⟩,12⟩

def splice (v : State) (b : Best) : State :=
  ⟨0,put (put v.reg (user 12) b.key) (user 13) b.freq,v.mem⟩

def patched (r : Tape) (b : Best) := put (put r 12 b.key) 13 b.freq

theorem patched_same {r m v} (h : Same r m v) (b : Best) :
    Same (patched r b) m (splice v b) :=
  ⟨fun i => by simp only [splice,patched,put,user_inj,h.1],h.2⟩

variable {A : List Nat} {a : Band.Params} {c : Bulk.Core}
  {l z : Nat} {r m : Tape} {v : State}

theorem answer_ok (h : Linked c A.length a) (hz : z≤A.length)
    (hr : Report A a.B l z r) (hs : Same r m v) :
    let w := answer a.board A.length (data a.board A) v
    Opt A (left a.B l z) (right a.B l z) w.val ∧
      w.time≤12+Band.Params.factorT c*a.B := by
  have h₁ : v.reg 1=l := (hs.1 1).trans hr.h1
  have h₂ : v.reg 2=z := (hs.1 2).trans hr.h2
  have he : a.board.B=a.B := rfl
  simp only [answer,hs.1 6,hs.1 13,hr.h6,hr.freq,he,h₁,h₂]
  split
  · rename_i ht
    have hx : 2*a.B≤inner A a.B l z := by omega
    have hi : firstCut a.B l ≤ finalCut a.B z := by
      have := a.bp
      apply Nat.le_of_not_gt; intro hn
      simp [inner,left,right,Nat.not_le.mpr hn,empty_peak A (Nat.le_refl _)] at hx
      omega
    have hh : a.board.z.F≤inner A a.B l z := Nat.le_trans h.limit hx
    rw [inner,left,right,ite_eq_left hi,ite_eq_left hi] at hh
    have hj : finalCut a.B z<a.Q :=
      (Nat.div_lt_iff_lt_mul a.bp).mpr (Nat.lt_of_le_of_lt hz h.clock.low)
    have eq : a.board.Q=a.Q := a.eq_q
    have hn : A.length<a.board.Q*a.board.B := by rw [eq,he]; exact h.clock.low
    obtain ⟨ho,ht'⟩ := call_ok hn hi (by rw [eq]; exact hj) hh
    rw [left,right,ite_eq_left hi,ite_eq_left hi]
    have hb := Nat.le_trans ht' a.time
    rw [h.schedule.core] at hb
    exact ⟨ho,Nat.add_le_add_left hb _⟩
  rename_i ht
  have hg := hr.fits
  rw [hr.freq] at hg
  exact ⟨⟨by simp only [Fits,hs.1 12]; exact hg,
    by change min _ _=inner A a.B l z; omega⟩, Nat.le_add_right _ _⟩

end RangeMode.Fine
