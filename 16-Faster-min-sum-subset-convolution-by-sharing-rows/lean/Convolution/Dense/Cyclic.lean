module

public import Convolution.Transform.Up

@[expose] public section
set_option autoImplicit false

/-! Exact cyclic multiplication at a power-of-two length. -/

namespace MSSC
variable {A I : Type} [Model A] {n p m : I → Nat} {x : I → A}
    {f g : I → Nat → Int}

/-- A single finite program requiring linear work in the length
up to polynomial factors in the exponent and input bit lengths.
The proof bound on inputs is never calculated by the program. -/
def cyclic_work (hx : Fast n x p) (hp : Poly n p)
    (af : Fast n x f) (ag : Fast n x g) (sf : ShortTable n f) (sg : ShortTable n g) :
    Work n x (fun i => cyclic (2^p i) (f i) (g i)) (fun i => 2^p i) := by
  apply (hx.pair (af.pair ag)).before
  refine ⟨Shifts.Plan.cost.program,?_⟩
  obtain ⟨u,hu,fu⟩ := sf.cap
  obtain ⟨v,hv,gv⟩ := sg.cap
  let c i := p i+u i+v i
  let z i : Shifts.Plan :=
    ⟨c i,p i,f i,g i,(by unfold c; omega),
      fun t => Nat.le_trans (fu i t)
        (Nat.pow_le_pow_right (by decide) (by unfold c; omega)),
      fun t => Nat.le_trans (gv i t)
        (Nat.pow_le_pow_right (by decide) (by unfold c; omega))⟩
  have w : Within n (fun i => Shifts.units (p i)) (fun i => 2^p i) := by
    apply Within.ofFactor ((hp.add (.const 1)).pow 10)
    exact fun _ => Nat.mul_le_mul_left _ (Nat.le_succ _)
  exact (((Shifts.Plan.cost.pull z).rebase ((hp.add hu).add hv)).budget w).realized

def clip (m : Nat) (f : Nat → Int) (i : Nat) := if i < m then f i else 0

theorem clip_short (m : I → Nat) (sf : ShortTable n f) :
    ShortTable n (fun i => clip (m i) (f i)) := by
  obtain ⟨a,ha,fa⟩ := sf.cap
  apply ShortTable.ofBound (Small.pow2 ha)
  intro i z
  unfold clip
  split
  · exact fa i z
  · exact Nat.zero_le _

end MSSC
