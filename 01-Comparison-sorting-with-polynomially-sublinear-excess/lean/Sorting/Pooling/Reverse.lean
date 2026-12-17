module

public import Sorting.Pooling.Reflect

@[expose] public section

/-!
# The pass determining a length below a known upper endpoint
-/

namespace Sorting.Pooling.Fold
open Finset

noncomputable section


open scoped Classical
open Tourney (size)

def Begun (δ : ℝ) {h : ℝ} (p : Start h) (z : Span) :=
  |z.hi-p.1.x| ≤ 2*δ ∧ |z.len-left p.2| ≤ 4*δ

structure Reverse {Z h : ℝ} (s : Setup Z h) (B a δ κ M σ : ℝ) (J : ℕ) : Prop where
  bp : 0 < B
  ap : 0 < a
  small : δ ≤ 1/1000
  kp : 0 < κ
  ml : 0 ≤ M
  sp : 0 < σ
  request : ∀ {v : ℝ} (hv : Usable v) {L : ℝ}, |L-v| ≤ 2*δ →
    Crown.Fits (s.inner hv) B L a (2*δ) J

namespace Reverse
variable {Z h B a δ κ M σ : ℝ} {J : ℕ} {s : Setup Z h}
  (r : Reverse s B a δ κ M σ J)
  {I Ω Q : Type} {g : I → Ω → ℝ} {f : Ω → Q → Bool} {P : Ω → Prop}
  {x : Lot I (Pt h)} {u : Finset I}

def pass (r : Reverse s B a δ κ M σ J) : Process (Pt h) (Start h) where
  B := B
  price := a
  extra := 0
  error := Crown.error B a+800*κ
  group := size J
  scale := σ
  pp := r.ap.le
  ep := by
    have := r.ap
    have := r.bp
    have := r.kp
    unfold Crown.error Crown.fund theta
    positivity
  gp := Nat.cast_nonneg _
  sp := r.sp
  pre := Tagged Pt.x δ
  post := Begun δ
  k := s.follow
  kernel := s.kernel
  plan := M • s.base
  aim := M • s.second
  nn := fun i => mul_nonneg r.ml (s.second_cap.1 i)
  covers := by rw [move_smul];exact le_rfl

def stop (_ : Reverse s B a δ κ M σ J) (x : Lot I (Pt h)) (u _ : Finset I) :=
  full x u κ (size J) = ∅

theorem at_bucket (hx : r.pass.Fits x) (hu : u ⊆ x.u) (hn : full x u κ (size J) ≠ ∅)
    (hz : ∀ i, Ready B (x.z i)) :
    ∃ (y : Finset I) (p : Pt h) (L : ℝ), y ⊆ u ∧ y.card = size J ∧ Usable p.x ∧
      |L-p.x| ≤ 2*δ ∧ ∀ i ∈ y, x.f i = p ∧ (x.z i).lo = 0 ∧ 1/200 ≤ (x.z i).hi ∧
        (x.z i).hi ≤ L ∧ L-(x.z i).hi ≤ 2*κ := by
  obtain ⟨i,hi⟩ := ne_empty_iff_nonempty.mp hn
  obtain ⟨hi,y,hy,he,hb⟩ := group_of_full hi r.kp (fun j _ => hz j)
  have hv := s.base_valid (Lot.allowed r.ml hx.2.2 (hu hi))
  have ht (j) (hj : j ∈ y) : Tagged Pt.x δ (x.f i) (x.z j) :=
    (hb j hj).1 ▸ (show Tagged Pt.x δ (x.f j) _ from hx.2.1 j (hu (hy hj)))
  obtain ⟨k,hk,hl⟩ := exists_max_image y (fun j => (x.z j).hi)
    (card_pos.mp (by rw [he,size];positivity))
  refine ⟨y,x.f i,(x.z k).hi,hy,he,hv,(ht k hk).2,?_⟩
  intro j hj
  have h₁ := (abs_le.mp (ht j hj).2).1
  refine ⟨(hb j hj).1,(ht j hj).1,by linarith only [h₁,hv.1,r.small],hl j hj,?_⟩
  linarith only [(abs_le.mp (hb k hk).2.2).2,(abs_le.mp (hb j hj).2.2).1]

theorem rules [DecidableEq I] (hx : r.pass.Fits x) (c : Oracle f P g)
    (hp : ∀ ω, P ω → Proper B g ω x.z) (hz : ∀ i, Ready B (x.z i)) (d₀ : Start h) :
    r.pass.Rules x f P g (r.stop x) := by
  intro u hu _ _ hn w hw
  obtain ⟨y,p,L,hy,hc,hv,hl,hb⟩ := r.at_bucket hx hu hn hz
  have he := r.request hv hl
  apply (reflect_grant he c hc (fun i hi => (hb i hi).2) hp (Prod.mk p) d₀ hw).ret
    (fun y' _ => ⟨y,∅,y'.z,y'.sent,y'.f⟩)
  intro ω _ o d ho
  refine ⟨hy,empty_subset _,?_,Nat.cast_le.mpr hc.le,ho.2.1,?_,?_,?_⟩
  · simp only [card_empty,add_zero,hc,size]
    positivity
  · simp only [union_empty]
    exact ho.1
  · intro i hi
    obtain ⟨j,_,hh,hd,hf⟩ := ho.2.2.1 i hi
    change Begun δ (o.f i) (o.z i)
    rw [hf]
    change |(o.z i).hi-p.x| ≤ 2*δ ∧ |(o.z i).len-left j| ≤ 4*δ
    rw [hh]
    exact ⟨hl,hd.trans_eq (by ring)⟩
  · dsimp only [pass]
    have he' := sum_congr (s₁ := y) (s₂ := y) rfl
      (fun i hi => congrArg (fun v => value w (s.follow v)) (hb i hi).1)
    rw [union_empty,zero_mul,add_zero,he',sum_const,nsmul_eq_mul,Setup.follow,dite_eq_left hv]
    exact ho.2.2.2

end Reverse

end
end Sorting.Pooling.Fold
