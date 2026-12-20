module

public import Lift.Density

/-! # Four normalized coordinates for a price -/
@[expose] public section

namespace VariableTree.Analysis

open DarbouxLog QReal SubtreeBudgetLog SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit SubtreeBudgetComb SubtreeBudgetProb Profiles Profiles.Sampling

variable {M n d j m : Nat}

/-- Charge, mixed density, and the two downstream components. -/
structure Point where
  c : QReal
  e : QReal
  l : QReal
  r : QReal

def Point.nn (x : Point) := 0 ≤ x.c ∧ 0 ≤ x.e ∧ 0 ≤ x.l ∧ 0 ≤ x.r
def light (p : Rat) : Rat := if p ≤ 1-p then p else 1-p

theorem light_le {p a : Rat} (h : a ≤ p) (g : a ≤ 1-p) : a ≤ light p := by
  unfold light; split <;> assumption

theorem light_frac {k n : Nat} (_hn : 0<n) (hk : k≤n) :
    (n:Rat) * light (fraction k n) = ((min k (n-k):Nat):Rat) := by
  have hp := ratio hk
  have hh := hp.eq
  have hl := hp.minus
  have hnn := rat_natCast_nonneg n
  unfold light; split
  · rename_i hu
    have ht := Rat.mul_le_mul_of_nonneg_left hu hnn
    rw [hh,hl,Rat.natCast_le_natCast] at ht
    rw [hh,Nat.min_eq_left ht]
  · rename_i hu
    have ht := Rat.mul_le_mul_of_nonneg_left (show 1-fraction k n≤fraction k n by grind) hnn
    rw [hh,hl,Rat.natCast_le_natCast] at ht
    rw [hl,Nat.min_eq_right ht]

def Point.small (x : Point) (p : Rat) :=
  x.nn ∧ x.e ≤ ofRat (light p) ∧ 2*x.l ≤ ofRat (light p) ∧ 2*x.r ≤ ofRat (light p)

noncomputable def coords (n : Nat) (s : Stat) (t : Nat) : Point where
  c := ofRat (fraction t n) * ln 2
  e := ofRat (fraction s.mixed n)
  l := ofRat (lTerm n s/n)
  r := ofRat (rTerm s/n)

theorem coords_nn (hn : 0<n) (s : Stat) (t : Nat) : (coords n s t).nn :=
  ⟨mul_nn (embed_nn (frac_nn _ _)) (ln_nonneg (by decide +kernel)),
    embed_nn (frac_nn _ _),
    embed_nn (rat_div_nonneg (impact_nn _ _ _) (rat_natCast_pos hn)),
    embed_nn (rat_div_nonneg (impact_nn _ _ _) (rat_natCast_pos hn))⟩

theorem reduced {a b : Rat} (hn : 0<n) (hle : a≤b) :
    ofRat (a/n) ≤ ofRat (b/n) :=
  ofRat_le_ofRat.mpr (rat_div_le_div_of_pos_right hle (rat_natCast_pos hn))

theorem reduced_two {a b : Rat} (hn : 0<n) (hle : 2*a≤b) :
    2*ofRat (a/n) ≤ ofRat (b/n) := by
  rw [← embed_two,← embed_mul,Rat.div_def,← Rat.mul_assoc,← Rat.div_def]
  exact reduced hn hle

theorem coords_small (hm : 0<m) {p : DataAt j} (hp : feasible d m p) (t : Nat) :
    (coords (width (d+j) m) (stat p) t).small (fraction (load p) (width (d+j) m)) := by
  have hn : 0 < width (d+j) m := width_pos hm
  have ha := (mixed_bounds hp)
  have hx := Rat.natCast_le_natCast.mpr (Nat.le_min.mpr ha)
  obtain ⟨hl,hr⟩ := counts_at hp
  have he := light_frac hn (feasible_bound hp)
  have hf := frac_eq (a:=min (load p) (width (d+j) m-load p)) hn
  have ho : light (fraction (load p) (width (d+j) m)) =
      fraction (min (load p) (width (d+j) m-load p)) (width (d+j) m) :=
    cancel_lt (rat_natCast_pos hn) (by grind)
  unfold Point.small; rw [ho]
  exact ⟨coords_nn hn _ _,reduced hn hx,reduced_two hn (Rat.le_trans (impact_le hl) hx),
    reduced_two hn (Rat.le_trans (impact_le hr) hx)⟩

theorem frac_scale (hn : 0<n) (t : Nat) :
    ofRat n * ofRat (fraction t n) = ofRat t := by rw [← embed_mul,frac_eq hn]

theorem red_scale (hn : 0<n) (x : Rat) :
    ofRat n * ofRat (x/n) = ofRat x := by
  rw [← embed_mul, Rat.mul_comm,rat_div_mul_cancel (Rat.ne_of_gt (rat_natCast_pos hn))]

theorem charge_eq (hn : 0<n) (s : Stat) (t : Nat) :
    ofRat n * (coords n s t).c = ofRat t * ln 2 := by
  dsimp only [coords];rw [← times_assoc,frac_scale hn]

theorem coord_eq (hn : 0<n) (s : Stat) (t : Nat) :
    ofRat n * (coords n s t).e = ofRat s.mixed ∧
    ofRat n * (coords n s t).l = ofRat (lTerm n s) ∧
    ofRat n * (coords n s t).r = ofRat (rTerm s) :=
  ⟨frac_scale hn _,red_scale hn _,red_scale hn _⟩

noncomputable def leftDebit (z : Rat) (x : Point) :=
  x.e*ln (bend z) + ofRat z*x.l + ofRat (shape z)*x.r

noncomputable def rightDebit (z : Rat) (x : Point) :=
  x.e*ln (bend z) + ofRat z*x.r + ofRat (shape z)*x.l

theorem debit_eq (hn : 0<n) (s : Stat) (t : Nat) (z : Rat) :
    ofRat n * leftDebit z (coords n s t) = lowCost n z s ∧
    ofRat n * rightDebit z (coords n s t) = highCost n z s := by
  obtain ⟨he,hl,hr⟩ := coord_eq hn s t
  simp only [leftDebit,rightDebit,lowCost,highCost,debit,ofRat_add,embed_mul,← he,← hl,← hr]
  grind

theorem component_eq {k s t : Nat} (hM : 0<M) (h : s≤k) :
    ofRat (impact k s t/((2*M:Nat):Rat)) =
    ofRat (piece (fraction s k)) * ofRat (fraction t M) := by
  rw [impact_piece k s t h,← embed_mul]
  congr 1
  apply cancel_lt (rat_natCast_pos (show 0<2*M by omega))
  rw [rat_div_mul_cancel (Rat.ne_of_gt (rat_natCast_pos (by omega))),
    Rat.natCast_mul,Rat.natCast_ofNat]
  have := frac_eq (a:=t) hM; grind

theorem component_fork (hM : 0<M) (s v : Stat) (t a b : Nat)
    (h : Legal M (s.ones+v.ones) s.ones) :
    let p := fraction (s.ones+v.ones) (2*M)
    let δ := fraction (v.ones-s.ones) (2*M)
    (coords (2*M) (s.join v) t).l =
      ofRat (piece (δ/(1-p))) * (coords M s a).e ∧
    (coords (2*M) (s.join v) t).r =
      ofRat (piece (δ/p)) * (coords M v b).e := by
  have hn : 0<2*M := by omega
  obtain ⟨ha,hb⟩ := h
  dsimp only [coords,lTerm,rTerm,Stat.join]
  rw [complement hn (by omega),frac_div _ _ hn,frac_div _ _ hn]
  exact ⟨component_eq hM (by omega),component_eq hM (by omega)⟩

end VariableTree.Analysis
