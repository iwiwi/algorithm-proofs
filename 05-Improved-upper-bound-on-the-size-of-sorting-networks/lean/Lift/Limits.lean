module

public import Lift.Ordered

/-! # Products and order on the Cauchy completion -/
@[expose] public section

namespace VariableTree.Analysis

open DarbouxLog QReal SubtreeBudgetLog SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit SubtreeBudgetComb SubtreeBudgetProb Profiles Profiles.Sampling

/- The logarithm library uses only addition and rational scaling.
For real coefficients of supporting planes we also need products. -/

theorem bounded (a : CSeq) :
    ∃ K : Rat, 0 < K ∧ ∃ N, ∀ n ≥ N, (a.seq n).abs ≤ K := by
  obtain ⟨N,h⟩ := a.cauchy 1 (by decide)
  refine ⟨(a.seq N).abs+1, by have := rat_abs_nonneg (a.seq N); grind, N, ?_⟩
  intro n hn
  have hd := h n N hn (Nat.le_refl _)
  have ht := rat_abs_add_le (a.seq n-a.seq N) (a.seq N)
  rw [Rat.sub_add_cancel] at ht
  grind

theorem close_mul (a b c d K e : Rat) (hK : 0<K) (_he : 0<e)
    (ha : a.abs ≤ K) (hd : d.abs ≤ K)
    (h₁ : (a-c).abs < e/(2*K)) (h₂ : (b-d).abs < e/(2*K)) :
    (a*b-c*d).abs < e := by
  have hp : 0<2*K := by grind
  have hu := Rat.mul_lt_mul_of_pos_right h₁ hp
  have hv := Rat.mul_lt_mul_of_pos_right h₂ hp
  rw [rat_div_mul_cancel (Rat.ne_of_gt hp)] at hu hv
  have hq := rat_mul_le_mul_of_nonneg_right ha (rat_abs_nonneg (b-d))
  have hr := Rat.mul_le_mul_of_nonneg_left hd (rat_abs_nonneg (a-c))
  have ht := rat_abs_add_le (a*(b-d)) ((a-c)*d)
  rw [rat_abs_mul,rat_abs_mul, show a*(b-d)+(a-c)*d=a*b-c*d by grind] at ht
  grind

theorem common (a d : CSeq) {e : Rat} (he : 0<e) :
    ∃ r : Rat, 0<r ∧ ∃ N, ∀ m n, N≤m → N≤n →
      ∀ b c, (a.seq m-c).abs < r → (b-d.seq n).abs < r →
      (a.seq m*b-c*d.seq n).abs < e := by
  obtain ⟨u,hu,L,hL⟩ := bounded a
  obtain ⟨v,hv,R,hR⟩ := bounded d
  have hk : 0 < u+v := by grind
  refine ⟨e/(2*(u+v)), rat_div_pos he (by grind), max L R, ?_⟩
  intro m n hm hn b c h₁ h₂
  apply close_mul _ _ _ _ _ _ hk he _ _ h₁ h₂
  · have := hL m (by omega); grind
  · have := hR n (by omega); grind

def product (a b : CSeq) : CSeq where
  seq := fun n => a.seq n * b.seq n
  cauchy := by
    intro e he
    obtain ⟨r,hr,N,hN⟩ := common a b he
    obtain ⟨u,hu⟩ := a.cauchy r hr
    obtain ⟨v,hv⟩ := b.cauchy r hr
    refine ⟨max N (max u v),fun m n hm hn => hN m n (by omega) (by omega) _ _
      (hu m n (by omega) (by omega)) (hv m n (by omega) (by omega))⟩

theorem mul_congr (a c b d : CSeq) (h : CSeq.Equiv a c) (g : CSeq.Equiv b d) :
    CSeq.Equiv (product a b) (product c d) := by
  intro e he
  obtain ⟨r,hr,N,hN⟩ := common a d he
  obtain ⟨u,hu⟩ := h r hr
  obtain ⟨v,hv⟩ := g r hr
  refine ⟨max N (max u v),fun n hn => hN n n (by omega) (by omega) _ _
    (hu n (by omega)) (hv n (by omega))⟩

scoped instance : Mul QReal :=
  ⟨QReal.lift₂ (fun a b => mk (product a b)) (fun _ _ _ _ h g => Quot.sound (mul_congr _ _ _ _ h g))⟩

theorem mul_def (a b : CSeq) : mk a * mk b = mk (product a b) := rfl

theorem eq_lim {a b : CSeq} (h : ∀ n, a.seq n = b.seq n) : mk a = mk b :=
  Quot.sound (fun e he => ⟨0,fun n _ => by rw [h n,Rat.sub_self,rat_abs_zero]; exact he⟩)

theorem total (a b : QReal) : a ≤ b ∨ b ≤ a := by
  refine ind₂ a b (fun u v => ?_)
  rw [le_def,le_def]
  apply Classical.or_iff_not_imp_left.mpr
  intro h
  obtain ⟨e,he,hf⟩ := Classical.not_forall.mp (show ¬∀ e, 0 < e →
      ∃ N, ∀ n ≥ N, u.seq n ≤ v.seq n+e from h) |>.imp
        (fun _ w => Classical.not_imp.mp w)
  obtain ⟨L,hL⟩ := u.cauchy (e/2) (by grind)
  obtain ⟨R,hR⟩ := v.cauchy (e/2) (by grind)
  have hz := Classical.not_forall.mp (fun hs => hf ⟨max L R,hs⟩)
  obtain ⟨m,hm⟩ := hz
  obtain ⟨hle,hgt⟩ := Classical.not_imp.mp hm
  intro t ht
  refine ⟨max L R,fun n hn => ?_⟩
  have h₀ := (rat_abs_lt_iff _ _).mp (hL m n (by omega) (by omega))
  have h₁ := (rat_abs_lt_iff _ _).mp (hR m n (by omega) (by omega))
  grind


scoped instance : LT QReal := ⟨fun x y => ¬ y ≤ x⟩

scoped instance : Std.IsLinearOrder QReal where
  le_refl := le_refl
  le_trans _ _ _ := le_trans
  le_antisymm _ _ := le_antisymm
  le_total := total

scoped instance : Std.LawfulOrderLT QReal where
  lt_iff a b := ⟨fun h => ⟨(total a b).resolve_right h,h⟩,fun h => h.2⟩

theorem gap {a b : CSeq} (h : mk a < mk b) :
    ∃ e : Rat, 0<e ∧ ∃ N, ∀ n ≥ N, a.seq n + e ≤ b.seq n := by
  obtain ⟨e,he,hf⟩ := Classical.not_forall.mp (show ¬∀ e, 0 < e →
      ∃ N, ∀ n ≥ N, b.seq n ≤ a.seq n+e from h) |>.imp
        (fun _ w => Classical.not_imp.mp w)
  obtain ⟨L,hL⟩ := a.cauchy (e/4) (by grind)
  obtain ⟨R,hR⟩ := b.cauchy (e/4) (by grind)
  obtain ⟨m,hm⟩ := Classical.not_forall.mp (fun hs => hf ⟨max L R,hs⟩)
  obtain ⟨hle,hgt⟩ := Classical.not_imp.mp hm
  refine ⟨e/2,by grind,max L R,fun n hn => ?_⟩
  have h₀ := (rat_abs_lt_iff _ _).mp (hL m n (by omega) (by omega))
  have h₁ := (rat_abs_lt_iff _ _).mp (hR m n (by omega) (by omega))
  grind

theorem mul_strict {x y z : QReal} (h : x < y) (g : 0 < z) : x*z < y*z := by
  refine Quot.inductionOn x (fun a => ind₂ y z fun b c h g => ?_) h g
  obtain ⟨e,he,N,hN⟩ := gap h
  obtain ⟨k,hk,M,hM⟩ := gap (a:=CSeq.const 0) (b:=c) g
  intro hb
  have hp := rat_mul_pos he hk
  obtain ⟨P,hP⟩ := hb (e*k/2) (by grind)
  let i := max P (max N M)
  have hi := hN i (by unfold i;omega)
  have hj : (0:Rat)+k ≤ c.seq i := hM i (by unfold i;omega)
  have hw : b.seq i*c.seq i ≤ a.seq i*c.seq i+e*k/2 := hP i (by unfold i;omega)
  have hv := rat_mul_le_mul_of_nonneg_right hi (show 0 ≤ c.seq i by grind)
  have hh := Rat.mul_le_mul_of_nonneg_left hj (Rat.le_of_lt he)
  grind

theorem times_comm (a b : QReal) : a*b=b*a := by
  refine ind₂ a b fun x y => eq_lim (a:=product x y) (b:=product y x) ?_
  exact fun _ => Rat.mul_comm _ _

theorem times_assoc (a b c : QReal) : a*b*c=a*(b*c) := by
  refine Quot.inductionOn a fun x => ind₂ b c fun y z =>
    eq_lim (a:=product (product x y) z) (b:=product x (product y z)) ?_
  exact fun _ => Rat.mul_assoc _ _ _

theorem dist (a b c : QReal) : a*(b+c)=a*b+a*c := by
  refine Quot.inductionOn a fun x => ind₂ b c fun y z =>
    eq_lim (a:=product x (CSeq.add y z)) (b:=CSeq.add (product x y) (product x z)) ?_
  exact fun _ => by simp only [product,CSeq.add]; grind

theorem embed_mul (a b : Rat) : ofRat (a*b) = ofRat a * ofRat b := by
  exact eq_lim (a:=CSeq.const (a*b)) (b:=product (CSeq.const a) (CSeq.const b)) (fun _ => rfl)

theorem scale_eq (a : Rat) (x : QReal) : a • x = ofRat a * x := by
  refine Quot.inductionOn x (fun b =>
    eq_lim (a:=CSeq.smul a b) (b:=product (CSeq.const a) b) (fun _ => rfl))

scoped instance : NatCast QReal := ⟨fun n => ofRat n⟩
scoped instance : IntCast QReal := ⟨fun n => ofRat n⟩
scoped instance (n : Nat) : OfNat QReal n := ⟨ofRat (n:Rat)⟩
scoped instance : SMul Nat QReal := ⟨fun n x => ofRat (n:Rat)*x⟩
scoped instance : SMul Int QReal := ⟨fun i x => ofRat (i:Rat)*x⟩
def power (x : QReal) : Nat → QReal
 | 0 => 1
 | n+1 => power x n * x
scoped instance : HPow QReal Nat QReal := ⟨power⟩

scoped instance : Lean.Grind.CommRing QReal where
  add_zero := QReal.add_zero
  add_comm := QReal.add_comm
  add_assoc := QReal.add_assoc
  mul_comm := times_comm
  mul_assoc := times_assoc
  mul_one := fun a => by rw [times_comm]; exact (scale_eq 1 a).symm.trans (one_smul a)
  one_mul := fun a => (scale_eq 1 a).symm.trans (one_smul a)
  left_distrib := dist
  right_distrib a b c := by rw [times_comm,dist,times_comm c a,times_comm c b]
  mul_zero := fun a => by rw [times_comm]; exact (scale_eq 0 a).symm.trans (zero_smul a)
  zero_mul := fun a => (scale_eq 0 a).symm.trans (zero_smul a)
  pow_zero _ := rfl
  pow_succ _ _ := rfl
  ofNat_succ := by
    intro n
    change ofRat ((n+1:Nat):Rat) = ofRat (n:Rat)+ofRat 1
    rw [Rat.natCast_add,ofRat_add]; rfl
  neg_add_cancel := QReal.neg_add_cancel
  sub_eq_add_neg := QReal.sub_eq_add_neg
  neg_zsmul := by
    intro i x
    change ofRat ((-i:Int):Rat)*x = -(ofRat (i:Rat)*x)
    rw [← scale_eq, ← scale_eq, Rat.intCast_neg,QReal.neg_smul]
  zsmul_natCast_eq_nsmul := by
    intro n x
    change ofRat ((n:Int):Rat)*x = ofRat (n:Rat)*x
    rw [Rat.intCast_natCast]
  intCast_ofNat := by
    intro n
    change ofRat ((n:Int):Rat)=ofRat (n:Rat); rw [Rat.intCast_natCast]
  intCast_neg := by
    intro i
    change ofRat ((-i:Int):Rat)= -ofRat (i:Rat); rw [Rat.intCast_neg,ofRat_neg]

scoped instance : Lean.Grind.OrderedRing QReal where
  add_le_left_iff := fun {a b} c => by
    refine ⟨fun h => QReal.add_le_add h (le_refl _), fun h => ?_⟩
    have ha := QReal.add_le_add h (le_refl (-c))
    simpa only [QReal.add_assoc,QReal.add_neg_cancel,QReal.add_zero] using ha
  zero_lt_one := fun h => absurd (ofRat_le_ofRat.mp (show ofRat 1 ≤ ofRat 0 from h)) (by decide)
  mul_lt_mul_of_pos_right := mul_strict
  mul_lt_mul_of_pos_left {a b c} h hc := by rw [times_comm c, times_comm c]; exact mul_strict h hc

end VariableTree.Analysis
