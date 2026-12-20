module

public import Coord.TwoHigh

/-! # Same-polarity encounters between simple promises -/
@[expose] public section
namespace Coordinated
open ButterflyBarrierLB SplitPriceProb SplitPriceCoupling SplinePotential Cells Cell SplineCore

namespace Plays
variable {S : Nat} {c : Scope S} {o : Bool} {i : Fin S} {μ : Law S}
variable {a b d : Bank S} {G J K : Guard S} {l k : List (Fin S)}
variable {X Y W Z : Obs S}

theorem shared (j k : Simple) (hj : j.degreeOne = true) (hk : k.degreeOne = true)
    (ha : ∀ x, (X x && Y x) ≤ W x) (hb : ∀ x, (X x || Y x) ≤ Z x)
    (he : ∀ x, W x ≤ Z x) (hw : Exact W l (Estimates.smaller j k)) (a b d : Bank S) :
    Play (.due false (simple j X a)) (.due false (simple k Y b)) (.done W)
      (.due false (simple .C Z d)) null null l := by
  have h1 := (Simple.one hj).1
  have h2 := (Simple.one hk).1
  apply retain _ _ ha hb he
  · intro μ hm hl
    have h := Estimates.both_one j k hj hk
    simp only [simple,Offer.deg,Role.deg,Offer.price,Role.credit,h1,hw hm hl,ε]
    grind
  · exact h1.trans h2.symm
  · change Simple.C.deg = j.deg+1; rw [h1]; decide +kernel

theorem CC (hi : c.fresh i) (hg : G.Fits c o s) (hj : J.Fits c o s)
    (hk : K.Fits c o (3/4)) (hle : ∀ x, (G.bit c o x || J.bit c o x) ≤ K.bit c o x)
    (a b d : Bank S) :
    ∃ W, Good c.next o W ∧
      Play (.due false (simple .C (G.bit c o) a)) (.due false (simple .C (J.bit c o) b))
        (.done W) (.due false (simple .K (K.bit c o) d)) null null
        (i::(G.t.touch++J.t.touch++K.t.touch)) := by
  let A := fun x => G.bit c o x && J.bit c o x
  let r := P (nominal S) A
  have hA : Good c o A := hg.good.and hj.good
  have hc : Exact A (G.t.touch++J.t.touch) r :=
    ((Reads.guard c o G).and (Reads.guard c o J)).exact
  have hr : r ≤ s := Rat.le_trans (P_le nominal_ok (f:=A) (g:=G.bit c o)
    (fun x => from_and_left _ _)) (by rw [Exact.nom hg.exact]; exact Rat.le_refl)
  have ham : ∀ x, indBool (A x) ≤ indBool (K.bit c o x) :=
    fun x => ib_le (bool_le_chain (from_and_left _ _) (bool_le_chain (to_or_left _ _) (hle x)))
  obtain ⟨w,hw,he,h1,h2⟩ := Target.blend hA.ind hk.good.ind
    (Exact.ind (hc.app_left K.t.touch)) (Exact.ind (Exact.app_right hk.exact _)) ham
    (r:=627/1000) (by unfold s at hr; grind) (by decide +kernel)
  refine ⟨draw o i w,level_draw hi hw,?_⟩
  refine retain (I:=simple .C (G.bit c o) a) (J:=simple .C (J.bit c o) b) (K:=simple .K (K.bit c o) d) rfl (by change Simple.K.deg = Simple.C.deg+1; decide +kernel)
    (fun x => draw_above o i (u:=w) (x:=x) (h1 x)) hle (fun x => draw_below o i (u:=w) (x:=x) (h2 x)) _ ?_
  intro μ hm hu
  have hh := Near.gain (P_unit hm _) (he.range hw) (he.draw hw hi hm hu)
    (d:=1) (by decide) (by decide)
  have := Estimates.both_C
  simp only [simple,Offer.deg,Role.deg,Offer.price,Role.credit,Simple.deg,ε]
  unfold grain at hh; grind

theorem KK (hi : c.fresh i) (hg : G.Fits c o (3/4)) (hj : J.Fits c o (3/4)) (a b : Bank S) :
    ∃ W Z, Good c.next o W ∧ Good c.next o Z ∧
      Play (.due false (simple .K (G.bit c o) a)) (.due false (simple .K (J.bit c o) b))
        (.done W) (.done Z) null null (i::(G.t.touch++J.t.touch)) := by
  let A := fun x => G.bit c o x && J.bit c o x
  let B := fun x => G.bit c o x || J.bit c o x
  let r := P (nominal S) A
  let p := max (742/1000) r
  let q := max (898/1000) (3/2-r)
  have ha : Good c o A := hg.good.and hj.good
  have hb : Good c o B := hg.good.or hj.good
  have hc : Exact A (G.t.touch++J.t.touch) r :=
    ((Reads.guard c o G).and (Reads.guard c o J)).exact
  have hd : Exact B (G.t.touch++J.t.touch) (3/2-r) := by
    intro μ hm hu; obtain ⟨h1,h2⟩ := Uniform.append.mp hu
    unfold B
    rw [P_or,hg.mass hm h1,hj.mass hm h2,show P μ (fun x => G.bit c o x && J.bit c o x) = r from hc hm hu]
    grind
  have hr : 9/16 ≤ r ∧ r ≤ 3/4 := by
    have h := Joint.of_good nominal_ok hg.good hj.good
    rw [Exact.nom hg.exact,Exact.nom hj.exact] at h; unfold r A; unfold Joint at h; grind
  have hm : 3/2-r ≤ q ∧ q ≤ 1 ∧ r ≤ p ∧ p ≤ q := by
    unfold p q; simp only [Rat.max_def]; grind
  obtain ⟨v,hv,hv',h1⟩ := hd.enlarge hb hm.1 hm.2.1
  have ham : ∀ x, indBool (A x) ≤ v x := fun x =>
    Rat.le_trans (ib_le (bool_le_chain (from_and_left _ _) (to_or_left _ _))) (h1 x)
  obtain ⟨w,hw,hw',h2,h3⟩ := Target.blend ha.ind hv hc.ind hv' ham hm.2.2.1 hm.2.2.2
  refine ⟨_,_,level_draw hi hw,level_draw hi hv,?_⟩
  refine settle_equal (I:=simple .K (G.bit c o) a) (J:=simple .K (J.bit c o) b) rfl (fun x => draw_above o i (u:=w) (x:=x) (h2 x))
    (fun x => draw_above o i (u:=v) (x:=x) (h1 x)) (fun x => draw_le o i (u:=w) (x:=x) (v:=v) (h3 x)) _ ?_
  intro μ hm hu
  have hwg := Near.gain (P_unit hm _) (hw'.range hw) (hw'.draw hw hi hm hu)
    (d:=2) (by decide) (by decide)
  have hvg := Near.gain (P_unit hm _) (hv'.range hv) (hv'.draw hv hi hm hu)
    (d:=4) (by decide) (by decide)
  have hh : 2*Simple.K.price ≤ 4*q+2*p+h p+h q := Estimates.KK hr.1 hr.2
  simp only [simple,Offer.deg,Role.deg,Offer.price,Role.credit,Simple.deg,ε]
  unfold grain at hwg hvg; grind

theorem separate (hi : c.fresh i) (j k : Simple) (hd : k.deg < j.deg)
    (hg : G.Fits c o j.bias) (hj : J.Fits c o k.bias) (a b : Bank S) :
    ∃ Z, Good c.next o Z ∧
      Play (.due false (simple j (G.bit c o) a)) (.due false (simple k (J.bit c o) b))
        (.done (J.bit c o)) (.done Z) null null (i::(G.t.touch++J.t.touch)) := by
  obtain ⟨h1,h2,h3⟩ := Estimates.separate j k hd
  obtain ⟨v,hv,he,hle⟩ := Exact.union hg.good hj.good hg.exact hj.exact
    (Reads.guard _ _ _) (Reads.guard _ _ _) h1 h2
  have hu : ∀ x, (G.bit c o x || J.bit c o x) ≤ draw o i v x :=
    fun x => draw_above o i (u:=v) (hle x)
  refine ⟨_,level_draw hi hv,?_⟩
  apply settle_ordered (fun x => bool_le_chain (to_or_left _ _) (hu x))
    (fun _ => Bool.le_refl _) (fun x => bool_le_chain (to_or_right _ _) (hu x))
  intro μ hm h
  have hd' : 0 ≤ j.deg+1 ∧ j.deg+1 ≤ 4 := by have := j.params false; grind
  have h4 := Near.gain (P_unit hm _) (he.range hv) (he.draw hv hi hm h) hd'.1 hd'.2
  have h5 := hj.mass hm (Uniform.append.mp (Uniform.cons.mp h).2).2
  simp only [simple,Offer.deg,Role.deg,Offer.price,Role.credit,h5,ε]
  unfold grain at h4; grind

end Plays
end Coordinated
