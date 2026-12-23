module

public import Convolution.Share.Leaders

@[expose] public section
set_option autoImplicit false

/-! Residues and additive shifts of mask keys. -/

namespace MSSC
abbrev Weights := List Nat
def phase (w : Weights) (a : Mask) : Int :=
  total (w.zip a) (fun p => if p.2 then (p.1 : Int) else 0)
def res (M : Nat) (x : Int) := (x % (M:Int)).toNat

variable {M m : Nat} {a b : Mask}
@[simp] theorem phase_cons (w : Weights) (z : Nat) (a : Mask) (x : Bool) :
    phase (z::w) (x::a) = (if x then (z:Int) else 0) + phase w a := by simp [phase]
theorem res_cast (h : 0 < M) (x : Int) : (res M x : Int) = x % M :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
theorem res_lt (h : 0 < M) (x : Int) : res M x < M := by
  have := Int.emod_lt_of_pos x (show 0 < (M:Int) by omega)
  unfold res; omega
theorem res_eq (h : 0 < M) (x y : Int) :
    res M x = res M y ↔ (x - y) % (M : Int) = 0 := by
  rw [← Int.emod_eq_emod_iff_emod_sub_eq_zero,← res_cast h,← res_cast h]
  omega

theorem res_add (h : 0 < M) (x y : Int) :
    (res M x + res M y)%M = res M (x+y) := by
  have e : (((res M x + res M y)%M : Nat):Int) = (res M (x+y):Int) := by
    rw [Int.natCast_emod,Int.natCast_add,res_cast h,res_cast h,res_cast h,← Int.add_emod]
  omega

variable {A I : Type} [Model A] {n : I → Nat} {x : I → A} {w : I → Weights} {v : I → Mask}
    {u : I → Nat} {z : I → Int}

def Known.phase (hw : Known n x w) (hv : Known n x v) :
    Known n x (fun i => MSSC.phase (w i) (v i)) := by
  have hz := hw.zip hv (.nat _ 0) (.bit _ false)
  have hp := ShortRows.arg hz.small.items x
  exact hz.total (f := fun _ p => if p.2 then (p.1:Int) else 0)
    (Known.choose hp.snd.fast hp.fst.cast (.int _ 0))

def Known.res (hu : Known n x u) (hz : Known n x z) (pos : ∀ i, 0 < u i) :
    Known n x (fun i => MSSC.res (u i) (z i)) :=
  (hz.imod hu.cast (by simpa)).toNat

end MSSC
