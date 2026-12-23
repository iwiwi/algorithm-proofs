module

public import Diameter.Machine.Incident
public import Diameter.Divide.Compute
public meta import Diameter.Machine.Emit

@[expose] public section

open Diameter Diameter.Machine Planar.QCircuit

set_option maxHeartbeats 2000000

/-! Direct access to the varying-length chains and their rotation. -/

namespace Diameter.Divide

def entering {D : Type} {m : D → Nat} (d : D) (i : Nat) (hi : i ≤ m d) : Flag m :=
  if p : i = 0 then .inl d else .inr (⟨(d,i-1),by dsimp;omega⟩,true)

theorem enter_eq {D : Type} {m : D → Nat} (d : D) (i : Nat) (hi : i ≤ m d) :
    entering d i hi = inward d i hi := by
  cases i <;> simp [entering,inward]

realize_program entering
realize_as inward by entering using enter_eq
realize_program outward
realize_program atCenter
realize_program other
realize_program reverse
realize_program edgeMap
realize_program home
realize_program label
realize_program sphere
realize_program stepPrice
realize_program price
realize_program_with row by intros; simp
realize_program value
realize_program offsets
realize_program rank
realize_program_with enumerate by
  intros
  simp [Buckets.scan.machineCost]
  omega
realize_program width
realize_program cuts
realize_program_with onChains by intros; simp
open Analysis Multiple
variable {V D F : Type} {A : Layout V D} {face : D → F} {m w : D → Nat}
    {n h f W z : Nat} {δ : V → V → Int} {r : Reward V}
variable (S : A.Sphere face n h f) (ok : A.Loopless) (d : D)
    (b : enough n) (p : W^wider ≤ n) (sparse : h ≤ 6*n)
    (r : Reward V) (w : D → Nat)

def byChains : Meter (V → Int) :=
  let a := enumerate S.darts (cuts w W)
  let u := onChains S ok d b p sparse r w a.out.ix
  ⟨u.out,a.work+5+u.work⟩

theorem by_eq : byChains S ok d b p sparse r w = compute S ok d b p sparse r w := rfl

realize_program_with byChains by pay_pass
realize_as compute by byChains using by_eq

end Diameter.Divide
