module

public import Lift.Root
public import Lift.ReserveLiftCover

/-! # Covering the outputs of a pruned matching tree -/
@[expose] public section
namespace VariableTree
open DarbouxLog SubQuadraticSort SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit ReserveLiftCover


variable {R n : Nat}

theorem width_root (R : Nat) : width (32*R) (2^(6*R)) = 2^(38*R) := by
  rw [width_eq,← Nat.pow_add]; congr 1; omega

theorem templates_small (hR : 512 ≤ R) (hp : 0<n) (hn : n ≤ countBound (32*R)) :
    ln (n:Rat) ≤ QReal.ofRat (((2^(38*R):Nat):Rat) / ((2^(R+14):Nat):Rat)) := by
  have h₀ := ln_mono (rat_natCast_pos hp) (Rat.natCast_le_natCast.mpr hn)
  rw [countBound, ln_nat_pow 2 (by decide),Rat.natCast_ofNat] at h₀
  have h₂ : ln 2 ≤ QReal.ofRat 1 := by
    have h := ln_le_sub_one (by decide : (0:Rat) < 2)
    rwa [show (2:Rat)-1=1 by decide +kernel] at h
  have h₁ := QReal.smul_le_smul_of_nonneg (rat_natCast_nonneg (2^(32*R))) h₂
  rw [← SubtreeBudgetLog.qreal_ofRat_mul, Rat.mul_one] at h₁
  refine QReal.le_trans (QReal.le_trans h₀ h₁) (QReal.ofRat_le_ofRat.mpr ?_)
  have hden : (0:Rat) < ((2^(R+14):Nat):Rat) := rat_natCast_pos (Nat.pow_pos (by decide))
  rw [rat_le_div_iff hden,← Rat.natCast_mul,← Nat.pow_add]
  exact Rat.natCast_le_natCast.mpr (Nat.pow_le_pow_right (by decide) (by omega))

theorem hamming (x y : Bits) : mismatch (n:=n) Fin.val x y = hammingDist n x y := by
  have e : (List.finRange n).map Fin.val = List.range n := by apply List.ext_getElem <;> simp
  rw [mismatch,weight,hammingDist,← e,List.countP_map]
  rfl

/-- Compile the finite condition into a fixed compressor, including the
list of all centers and the guarantees needed for the all-width transfer. -/
theorem compressor (hR : 512 ≤ R) (hs : Condition R) :
    ∃ net : Net, ∃ C : List Bits,
      (∀ g ∈ net, g.1 < g.2 ∧ g.2 < 2^(38*R)) ∧
      price*net.length ≤ maxCost R * 2^(38*R) ∧
      0<C.length ∧
      ln (C.length:Rat) ≤ QReal.ofRat (((2^(38*R):Nat):Rat) / ((2^(R+14):Nat):Rat)) ∧
      ∀ v : Bits, ∃ w ∈ C,
        2^(R+18)*hammingDist (2^(38*R)) (applyCEs net v) w ≤ 2^(38*R) := by
  obtain ⟨T,hT,hval⟩ := hs
  obtain ⟨net,C,ho⟩ := compile (R:=R) T hT Fin.val (fun _ _ h => Fin.ext h) .middle
    0 (Nat.zero_le _) (by rw [Nat.zero_add]; exact horizon R hR)
  refine ⟨net,C,?_,?_,ho.nonempty,templates_small hR ho.nonempty ho.count,?_⟩
  · intro g hg
    obtain ⟨he,_,⟨j,hj⟩⟩ := ho.wires g hg
    exact ⟨he,by rw [← width_root,← hj]; exact j.isLt⟩
  · have h := ho.cost
    rwa [Nat.zero_mul,Nat.add_zero,width_root] at h
  · intro v
    obtain ⟨A,hA⟩ := hval (v ∘ Fin.val)
    obtain ⟨w,hw,hb⟩ := ho.close v hA (Progress.start R)
    have hr := Limit.root hR hA.bounds.2 hb
    rw [hamming,width_root] at hr
    exact ⟨w,hw,hr⟩

end VariableTree
