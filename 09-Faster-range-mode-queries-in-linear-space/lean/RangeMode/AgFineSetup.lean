module

public import RangeMode.AgAssembler

@[expose] public section

namespace RangeMode.AG
open RAM Machine

/-- Temporary RAM address budget, including input, permanent tables,
alignment gaps and temporary arrays. -/
def reserveFactor : Nat := 2^64

theorem path_tail {M w t : Nat} {p : Program} {s u : State}
    (h : Machine.Path M p w s u t) (i : Nat) (hi : M≤i) : u.mem i=s.mem i := by
  induction h with
  | stay => rfl
  | @step s ins _ ok =>
    cases ins <;> first | rfl | skip
    simp only [exec,put]
    unfold Machine.Access at ok
    rw [ite_eq_right (by omega)]
  | join _ _ h₁ h₂ => exact h₂.trans h₁

namespace Subject

theorem reserve_fits (i : Subject) : reserveFactor*i.n<2^Concrete.width i.n := by
  rw [word i.link]
  have hl := large i.a
  apply Nat.lt_trans (Nat.mul_lt_mul_of_pos_left (link_small i.link)
    (by unfold reserveFactor; exact Nat.pow_pos (by decide)))
  unfold reserveFactor Band.Params.N
  rw [←Nat.pow_add]
  exact within (by omega)

theorem reserve_long (i : Subject) : kept i.n<reserveFactor*i.n :=
  Nat.mul_lt_mul_of_pos_right (by decide : 16384<reserveFactor) i.pos

theorem cap_long (i : Subject) : Concrete.cap i.n ≤ reserveFactor*i.n :=
  Nat.mul_le_mul_right i.n (by decide : 128≤reserveFactor)

def simpleTime (i : Subject) := i.n*i.a.Q

theorem time_pos (i : Subject) : 0<i.simpleTime :=
  Nat.mul_pos i.pos (Nat.pow_pos (by decide))

theorem time_charge (i : Subject) (C : Nat) :
    Charge 0 (2*C+1) i.n (C*i.simpleTime) := by
  constructor
  · unfold simpleTime
    rw [← (show i.a.B=parameter i.n from scale (A:=i.A) i.link),Nat.mul_assoc,Nat.mul_assoc]
    have h := Nat.mul_le_mul_left C (Nat.mul_le_mul_left i.n i.link.clock.high)
    apply Nat.le_trans h
    rw [Nat.succ_mul (2*C),Nat.pow_two]
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_add_right ..)
  simp [FastPreparation]

end Subject

structure Front extends Subject where
  m : Tape
  book : Fine.Book A toSubject.a.B toSubject.a.Q m
  blank : ∀ j, Concrete.cap toSubject.n ≤ j → m j=0

def simpleStart := Block.command (Fine.prepareCmd (Cross.Wide.factorW Bulk.standard 1))

theorem simple_init (i : Subject) :
    ∃ (r : Tape) (d : Front), d.toSubject=i ∧ r 0=12*i.n ∧
      Goes (i.arena reserveFactor) simpleStart (input [i.n]) (Positions.key i.A)
        r d.m (1200*i.simpleTime*simpleStart.len) := by
  obtain ⟨u,v,hu,hb,he⟩ := Fine.construct i.link.clock i.link.rank i.keys
  have hw := Nat.le_of_lt (Concrete.cap_fits i.pos)
  have hs : Same (input [i.n]) (Positions.key i.A) (startPre i.A) :=
    Same.init [_] _ (by simp)
  obtain ⟨r,hr,hr'⟩ := viaExec (a:=i.arena reserveFactor) (x:=input [i.n]) he hw
    i.cap_long (Or.inl rfl) hs i.valid
  refine ⟨r,⟨i,v,hb,?_⟩,rfl,(hr'.1 0).trans hu,hr⟩
  intro j hj
  obtain ⟨_,_,hp,_,ha,_⟩ := he.compile hw hs i.valid (At.here _)
  have hh := path_tail hp j hj
  rw [ha.2] at hh
  rw [hh]
  have hj' : i.A.length≤j := by unfold Concrete.cap Subject.n at hj; omega
  change (i.A[j]?).getD 0=0
  rw [List.getElem?_eq_none hj']; rfl

end RangeMode.AG
