module

public import Coord.Nominal

/-! # Choosing ordered levels before changing the law -/
@[expose] public section
namespace Coordinated
open ButterflyBarrierLB SplitPriceProb SplitPriceCoupling SplinePotential Cells SplineCore

variable {S : Nat} {c : Scope S} {o : Bool} {i : Fin S} {μ : Law S}
variable {Y Z : Obs S} {l k : List (Fin S)} {p q r : Rat}

def Target (u : Amount S) (l : List (Fin S)) (p : Rat) :=
  ∀ {μ : Law S}, IsLaw μ → Uniform μ l → E μ u = p

theorem Exact.ind (he : Exact Y l p) : Target (fun x => indBool (Y x)) l p := he

theorem Target.blend {u v : Amount S} (hu : Level c o u) (hv : Level c o v)
    (he : Target u l p) (hf : Target v l q) (hle : ∀ x, u x ≤ v x)
    (hp : p ≤ r) (hq : r ≤ q) :
    ∃ w, Level c o w ∧ Target w l r ∧ (∀ x, u x ≤ w x) ∧ (∀ x, w x ≤ v x) := by
  obtain ⟨a,ha,h⟩ := Cells.mix_repr hp hq
  refine ⟨fun x => Cells.mix a (u x) (v x),⟨?_,?_,?_⟩,?_,
    fun x => (Cells.mix_between (hle x) ha).1,fun x => (Cells.mix_between (hle x) ha).2⟩
  · intro x y hx; simp only [hu.visible _ _ hx,hv.visible _ _ hx]
  · intro x y hx; exact Cells.mix_mono ha (hu.rising _ _ hx) (hv.rising _ _ hx)
  · intro x; exact Cells.mix_unit ha (hu.range _) (hv.range _)
  · intro μ hm hl
    have hm1 := he hm hl; have hm2 := hf hm hl
    simp only [E,Cells.mix,expProd_add,expProd_mul_left] at hm1 hm2 h ⊢
    rw [hm1,hm2]; exact h

theorem Exact.enlarge (hy : Good c o Y) (he : Exact Y l p) (hp : p ≤ q) (hq : q ≤ 1) :
    ∃ v, Level c o v ∧ Target v l q ∧ ∀ x, indBool (Y x) ≤ v x := by
  obtain ⟨v,hv,he',hle,_⟩ := Target.blend hy.ind
    (Level.const c o (a:=1) (by unfold unit; decide +kernel))
    he.ind (q:=1) (fun hm _ => E_same hm _) (fun x => (ib_range _).2) hp hq
  exact ⟨v,hv,he',hle⟩

theorem Exact.union (hy : Good c o Y) (hz : Good c o Z)
    (hp : Exact Y l p) (hq : Exact Z k q) (h1 : Reads Y l) (h2 : Reads Z k)
    (hr : p+q-p*q ≤ r) (hr' : r ≤ 1) :
    ∃ v, Level c o v ∧ Target v (l++k) r ∧ ∀ x, indBool (Y x || Z x) ≤ v x := by
  apply Exact.enlarge (hy.or hz) (h1.or h2).exact _ hr'
  have h := (Joint.of_good nominal_ok hy hz).1
  rw [P_or,hp.nom,hq.nom]
  rw [hp.nom,hq.nom] at h; grind

theorem Target.draw {v : Amount S} (hv : Level c o v) (he : Target v l p)
    (hi : c.fresh i) (hm : IsLaw μ) (hl : Uniform μ (i::l)) :
    Near (P μ (Coordinated.draw o i v)) p := by
  obtain ⟨hun,hx⟩ := Uniform.cons.mp hl
  rw [←he hm hx]; exact hv.mean hm hun hi

theorem Target.range {v : Amount S} (hv : Level c o v) (he : Target v l p) :
    unit p := by rw [←he nominal_ok (fun _ _ => rfl)]; exact E_unit nominal_ok hv.range

theorem Near.gain {p q d : Rat} (hp : unit p) (hq : unit q) (hne : Near p q) (hd : 0 ≤ d)
    (hd' : d ≤ 4) : d*q + SplineCore.h q ≤ d*p + SplineCore.h p + 70*grain := by
  have hh := hne.price hp hq
  have he := Rat.mul_le_mul_of_nonneg_left hne.1 hd
  unfold grain at hh he ⊢
  grind

end Coordinated
