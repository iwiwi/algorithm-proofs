module

public import Lift.LogTilt

/-! # The two component costs in terms of integer counts -/
@[expose] public section

namespace VariableTree.Analysis

open DarbouxLog QReal SubtreeBudgetLog SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit SubtreeBudgetComb SubtreeBudgetProb Profiles Profiles.Sampling

variable {d m j n k s t A B : Nat}

/-- Contribution before division by the width. Here k is one of
the two populations, s is the number of mixed pairs, and t is
the number of mixed pairs on that side at the next level. -/
def impact (k s t : Nat) : Rat := (s:Rat) * fraction t (k+s)

theorem frac_eq {a b : Nat} (h : 0<b) : (b:Rat)*fraction a b = a := by
  rw [Rat.mul_comm]; exact rat_div_mul_cancel (Rat.ne_of_gt (rat_natCast_pos h))

theorem double_frac (a b : Nat) : fraction a (2*b) = fraction a b / 2 := by
  by_cases h : b=0
  · subst b; simp [fraction,Rat.div_def]
  apply cancel_lt (rat_natCast_pos (show 0<2*b by omega))
  have h₁ := frac_eq (a:=a) (show 0<2*b by omega)
  have h₂ := frac_eq (a:=a) (show 0<b by omega)
  rw [Rat.natCast_mul,Rat.natCast_ofNat] at h₁ ⊢
  grind

theorem diagonal_term (s A B t : Nat) (ht : t ≤ B) :
    s * (1-2*((2:Rat)⁻¹*base (fraction t A) (fraction B B))) =
      s * fraction t (2*A) := by
  rw [double_frac]
  by_cases h : B=0
  · subst B; rw [show t=0 by omega]; simp [fraction,base,Rat.div_def]; grind
  have h₁ := frac_eq (a:=B) (show 0<B by omega)
  have h₂ : fraction B B = 1 := cancel_lt (rat_natCast_pos (show 0<B by omega)) (by grind)
  rw [h₂, show (2:Rat)⁻¹=1/2 by decide +kernel]; unfold base; grind

theorem opposite_term (s A B t : Nat) (ht : t ≤ A) :
    A * (1-base (fraction t A) (fraction s B)) =
      s * fraction t (2*B) := by
  rw [double_frac]
  by_cases h : B=0
  · subst B; simp [fraction,base]; grind
  have h₁ := (ratio ht).eq
  have h₂ := frac_eq (a:=s) (show 0<B by omega)
  have h₃ := frac_eq (a:=t) (show 0<B by omega)
  apply cancel_lt (rat_natCast_pos (show 0<B by omega))
  unfold base; grind

theorem mixed_bounds {p : DataAt j} (hp : feasible d m p) :
    (stat p).mixed ≤ load p ∧ (stat p).mixed ≤ width (d+j) m - load p := by
  cases p with
  | leaf k => simp [stat]
  | @fork j a b =>
    have hh := feasible_bound hp.2.1
    simp only [stat,Stat.join,ones_eq,load]
    change _ ∧ _ ≤ 2*width (d+j) m - _
    omega

theorem z_gain {p : DataAt j} (_hp : feasible d m p) (a : Nat) :
    zGain d m p a = base (fraction (stat p).mixed (width (d+j) m - load p)) (fraction a (load p)) := by
  cases p with
  | leaf k => simp [stat,zGain,base,fraction,Rat.div_def]; grind
  | @fork j a b =>
    rw [zGain,zeroGain,avoidZero,stat,load,Stat.join,ones_eq,ones_eq]
    rw [show load a+load b-2*load a=load b-load a by omega]
    rfl

theorem o_gain {p : DataAt j} (_hp : feasible d m p) (a : Nat) :
    oGain d m p a = base (fraction (stat p).mixed (load p)) (fraction a (width (d+j) m-load p)) := by
  cases p with
  | leaf k => simp [stat,oGain,base,fraction,Rat.div_def]; grind
  | @fork j a b =>
    rw [oGain,oneGain,avoidOne,stat,load,Stat.join,ones_eq,ones_eq]
    rw [show load a+load b-2*load a=load b-load a by omega]
    rfl


def lTerm (n : Nat) (p : Stat) := impact (n-p.ones) p.mixed p.low
def rTerm (p : Stat) := impact p.ones p.mixed p.high

theorem left_impact {p q : DataAt j} (h : feasible d m (.fork p q)) :
    let k := load p + load q
    let s := k-2*load p
    let n := width (d+j) m
    let l := n + load p - k
    let x := stat (.fork p q)
    (s:Rat) * (1-2*lowV d m p) = lTerm (2*n) x ∧
    (l:Rat) * (1-lowW d m p q) = rTerm x := by
  obtain ⟨hp,hq,hl⟩ := h
  have ha := hl.left
  have hb := feasible_bound hq
  have hs : load p+load q-2*load p = load q-load p := by omega
  have hz : 2*width (d+j) m - (load p + load q) + (load q - load p) =
    2*(width (d+j) m - load p) := by omega
  have ho : load p+load q+(load q-load p) = 2*load q := by omega
  have he : width (d+j) m + load p - (load p+load q) = width (d+j) m - load q := by omega
  simp only [hs,he,lowV,lowW,z_gain hp,z_gain hq,lTerm,rTerm,impact,stat,Stat.join,ones_eq,hz,ho]
  exact ⟨diagonal_term _ _ _ _ (mixed_bounds hp).1,opposite_term _ _ _ _ (mixed_bounds hq).2⟩

theorem right_impact {p q : DataAt j} (h : feasible d m (.fork p q)) :
    let k := load p + load q
    let s := k-2*load p
    let n := width (d+j) m
    let l := load p
    let x := stat (.fork p q)
    (s:Rat) * (1-2*highV d m q) = rTerm x ∧
    (l:Rat) * (1-highW d m p q) = lTerm (2*n) x := by
  obtain ⟨hp,hq,hl⟩ := h
  have ha := hl.left
  have hb := feasible_bound hq
  have hs : load p+load q-2*load p = load q-load p := by omega
  have hz : 2*width (d+j) m - (load p + load q) + (load q - load p) =
    2*(width (d+j) m - load p) := by omega
  have ho : load p+load q+(load q-load p) = 2*load q := by omega
  simp only [hs,highV,highW,o_gain hp,o_gain hq,lTerm,rTerm,impact,stat,Stat.join,ones_eq,hz,ho]
  exact ⟨diagonal_term _ _ _ _ (mixed_bounds hq).2,opposite_term _ _ _ _ (mixed_bounds hp).1⟩

end VariableTree.Analysis
