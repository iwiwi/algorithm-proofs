module

public import Fast.CPort

@[expose] public section
namespace Fast.Cascade
open Mat

variable {F D I J : Type} [Field F] [Fintype D] [DecidableEq D]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def permAux (I J : Type) (s : Ortho D) : Equiv.Perm (Grid I J D) :=
  Equiv.prodCongr (Equiv.refl _) (s.lift I)

omit [DecidableEq D] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem focus_perm (j : J) (s : Ortho D) (x : Grid I J D) :
    focus j (permAux I J s x) = (pad s).lift I (focus j x) := by
  funext i
  cases i <;> rfl

omit [DecidableEq D] in
theorem shift_block (u v : Direction D) (s : Ortho D) (j : J) :
    let a := permAux I J s
    re (block F I (u.roll s).swap (v.roll s).swap j) a a =
      block F I u.swap v.swap j := by
  intro a
  funext x y
  change block F I _ _ j (permAux I J s x) (permAux I J s y) = _
  rw [block,block,along_apply,along_apply,focus_perm,focus_perm]
  have e : ∀ z, rest j (permAux I J s z) = rest j z := fun _ => rfl
  rw [e,e]
  congr 1
  unfold re
  rw [v.rolled,u.rolled]
  exact congrFun (congrFun (Ortho.lift_axis (F:=F) (I:=I) (pad s)) _) _

omit [DecidableEq D] in
theorem aux_invariant (s : Ortho D) :
    re (allAux F I J D) (permAux I J s) (permAux I J s) = allAux F I J D := by
  funext x y
  change idm F _ x.1 y.1 *
    power D (axisH F I) (s.lift I x.2) (s.lift I y.2) = _
  rw [show power D (axisH F I) (s.lift I x.2) (s.lift I y.2) =
    power D (axisH F I) x.2 y.2 from congrFun (congrFun s.lift_axis x.2) y.2]
  rfl

theorem transfer_eq (h2 : (2:F) ≠ 0) (j : J) (s : Ortho D) {u v : Direction D}
    {C : D → Bool} (hu : ∀ i, C i = false → (u.roll s).x i = 0)
    (hv : ∀ i, C i = true → (v.roll s).x i = 0) :
    re (aux F I J C ⊚ core F I (u.roll s) (v.roll s) j ⊚ aux F I J C)
      (permAux I J s) (permAux I J s) =
      block F I u.swap v.swap j ⊚ allAux F I J D := by
  rw [core_eq h2 j hu hv,← mul_re _ _ _ (permAux I J s),shift_block,aux_invariant]

theorem aux_sq (h2 : (2:F) ≠ 0) :
    allAux F I J D ⊚ allAux F I J D = idm F _ := by
  rw [allAux,mul_kron,power_square h2,id_mul,kron_id]

omit [DecidableEq D] in
theorem block_stage (u : Direction D) (j : J) :
    block F I u.swap u.swap j =
      oneAxis j (axisH F I) ⊠ power D (axisH F I) := by
  rw [block_same,query,along_tensor]

end Fast.Cascade
