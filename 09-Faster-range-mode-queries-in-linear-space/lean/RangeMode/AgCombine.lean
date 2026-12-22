module

public import RangeMode.AgFront

@[expose] public section

namespace RangeMode.AG
open RAM Machine

/-- The two constructors can use a common time bound. Its coefficient
is chosen only after code generation. -/
def ScheduleCost (e : Nat) (t : Subject → Nat) :=
  ∀ C, ∃ D, ∀ i : Subject, Charge e D i.n (C*(t i+1))

def MakeFine (t : Subject → Nat) :=
  ∃ (b : Block) (C : Nat), ∀ i : Subject, ∃ (r : Tape) (d : Front),
    d.toSubject=i ∧ r 0=12*i.n ∧ Goes (i.arena reserveFactor) b
      (input [i.n]) (Positions.key i.A) r d.m (C*(t i+1))

def MakeHigh (t : Subject → Nat) :=
  Act Front.env Front.out (fun i => t i.toSubject)

theorem assemble {e : Nat} {t : Subject → Nat} (ht : ScheduleCost e t)
    (hf : MakeFine t) (hh : MakeHigh t) : Assembler e := by
  obtain ⟨b,C,hb⟩ := hf
  obtain ⟨q,D,hq⟩ := Front.compile hh
  obtain ⟨E,hE⟩ := ht (C+D)
  refine ⟨b.seq q,reserveFactor,E,?_⟩
  intro i
  obtain ⟨r,d,he,hr,hg⟩ := hb i
  subst i
  obtain ⟨u,v,hw,hs,hu⟩ := hq d r hr (hg.valid d.toSubject.valid)
  have ht' := hE d.toSubject
  rw [Nat.add_mul] at ht'
  exact ⟨u,v,_,hg.seq hw,hs,hu,ht'⟩

theorem simple_cost : ScheduleCost 0 Subject.simpleTime := by
  intro C
  refine ⟨2*(C*2)+1,?_⟩
  intro i
  apply (i.time_charge (C*2)).mono (Nat.le_refl _)
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (by have := i.time_pos; omega)

theorem simple_fine : MakeFine Subject.simpleTime := by
  refine ⟨simpleStart,1200*simpleStart.len,?_⟩
  intro i
  obtain ⟨r,d,hd,hr,hg⟩ := simple_init i
  refine ⟨r,d,hd,hr,hg.le ?_⟩
  rw [Nat.mul_right_comm]
  exact Nat.mul_le_mul_left _ (Nat.le_succ _)

theorem simple_of_high (hh : MakeHigh Subject.simpleTime) : Simple (fun _ => True) :=
  (assemble simple_cost simple_fine hh).simple

end RangeMode.AG
