module

public import Lift.Budget

/-! # A numerical sufficient condition on the two-variable strip -/
@[expose] public section

namespace VariableTree.Analysis

open DarbouxLog QReal SubtreeBudgetLog SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit SubtreeBudgetComb SubtreeBudgetProb Profiles Profiles.Sampling

/-- Intercept, price of normalized charge, price of mixed pairs and
two downstream prices. Units include the density-dependent factors. -/
structure Plane where
  a : QReal
  b : QReal
  g : QReal
  l : QReal
  r : QReal

def Plane.read (A : Plane) (x : Point) := A.a+A.b*x.c+A.g*x.e+A.l*x.l+A.r*x.r

def Plane.blend (A B : Plane) (v : QReal) : Plane :=
  ⟨v*A.a+(1-v)*B.a, v*A.b+(1-v)*B.b, v*A.g+(1-v)*B.g,
    v*A.l+(1-v)*B.l, v*A.r+(1-v)*B.r⟩

def Plane.cap (A : Plane) (p : Rat) : Plane :=
  ⟨A.a+ofRat (light p)*(A.g+ofRat (1/2)*(A.l+A.r)),A.b,0,0,0⟩

def Plane.positive (A : Plane) :=
  0 ≤ A.b ∧ 0 ≤ A.g ∧ 0 ≤ A.l ∧ 0 ≤ A.r

abbrev Family := History → Rat → Plane → Prop

/-- Binary convex combinations generate all finite mixtures.
The last operation replaces three prices by an upper bound on
their total contribution. -/
inductive Hull (T : Family) (h : History) (p : Rat) : Plane → Prop
  | single {A} (ha : T h p A) : Hull T h p A
  | mix {A B v} (hv : 0 ≤ v) (hv' : v ≤ 1)
      (ha : Hull T h p A) (hb : Hull T h p B) : Hull T h p (A.blend B v)
  | cap {A} (ha : Hull T h p A) (hn : A.positive) : Hull T h p (A.cap p)

def tolerance (R : Nat) := (8:Rat) / scale R

def Edge (A B : Plane) (r z : Rat) (k u : QReal) (same other : QReal) : Prop :=
  ofRat r*B.b ≤ A.b+u ∧
  ofRat r*B.g ≤ u*ln (bend z)+2*k*ofRat (piece z) ∧
  ofRat r*same ≤ u*ofRat z ∧ ofRat r*other ≤ u*ofRat (shape z)

/-- Normalization divides all child inequalities by rho. The
multipliers in rate are the physical edge factors M_i / rho. -/
def Transition (R : Nat) (h : History) (p δ : Rat) (A B C : Plane) (u : QReal) : Prop :=
  0 ≤ u ∧
  Edge A B h.rate (δ/(1-p)) A.l u B.l B.r ∧
  Edge A C h.reflect.rate (δ/p) A.r u C.r C.l ∧
  ofRat h.rate*B.a+ofRat h.reflect.rate*C.a+u*reserve R p δ ≤
    2*(A.a+A.g*ofRat δ+A.b*IRat p δ)+ofRat (tolerance R)

/-- No network, count, or random variable occurs in this condition.
All densities and split parameters are rational. Each certificate
entry is allowed real coordinates. -/
structure Tables (R : Nat) (T : Family) : Prop where
  floor : ∀ h p, 0≤p → p≤1 → ∀ A, T h p A → A.positive ∧
    ofRat (light p) ≤ ofRat ((2^43:Nat):Rat)*A.a
  free : ∀ h p, 0≤p → p≤1 → ∃ a, a ≤ 8 ∧ T h p ⟨a,0,0,0,0⟩
  step : ∀ h p, 0≤p → p≤1 → ∀ A, T h p A →
    ∀ δ, 0≤δ → δ≤p → δ≤1-p →
    ∃ B C u, Hull T h.lower (p-δ) B ∧ Hull T h.upper (p+δ) C ∧ Transition R h p δ A B C u

variable {R : Nat} {T : Family} {h : History} {p δ : Rat} {x y z : Point}
  {A B C : Plane} {u : QReal}

theorem plane_nn (hx : x.nn) (ha : A.positive) : A.a ≤ A.read x := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hx
  obtain ⟨g₁,g₂,g₃,g₄⟩ := ha
  have := mul_nn g₁ h₁
  have := mul_nn g₂ h₂
  have := mul_nn g₃ h₃
  have := mul_nn g₄ h₄
  unfold Plane.read;grind

theorem plane_blend {q : QReal} (hq : 0≤q) (hq' : q≤1)
    (ha : u ≤ A.read x) (hb : u ≤ B.read x) : u ≤ (A.blend B q).read x := by
  have := mul_le_left ha hq
  have := mul_le_left hb (show 0≤1-q by grind)
  unfold Plane.read Plane.blend at *;grind

theorem plane_cap (hx : x.small p) (ha : A.positive) : A.read x ≤ (A.cap p).read x := by
  obtain ⟨_,h₁,h₂,h₃⟩ := hx
  obtain ⟨_,g₁,g₂,g₃⟩ := ha
  have hf : 2*ofRat (1/2)=1 := by
    rw [← embed_two,← embed_mul,← embed_one]
    exact congrArg ofRat (by decide +kernel)
  have := mul_le_left h₁ g₁
  have h₂' : x.l ≤ ofRat (light p)*ofRat (1/2) := by
    apply cancel_q (embed_pos (show (0:Rat)<2 by decide +kernel))
    rw [embed_two,show 2*(ofRat (light p)*ofRat (1/2))=ofRat (light p) by
      rw [times_comm (ofRat (light p)),← times_assoc,hf]; grind]
    exact h₂
  have h₃' : x.r ≤ ofRat (light p)*ofRat (1/2) := by
    apply cancel_q (embed_pos (show (0:Rat)<2 by decide +kernel))
    rw [embed_two,show 2*(ofRat (light p)*ofRat (1/2))=ofRat (light p) by
      rw [times_comm (ofRat (light p)),← times_assoc,hf]; grind]
    exact h₃
  have := mul_le_left h₂' g₂
  have := mul_le_left h₃' g₃
  dsimp only [Plane.read,Plane.cap]
  grind

theorem hull_le (hx : x.small p) (hu : ∀ A, T h p A → u ≤ A.read x) (ha : Hull T h p A) :
    u ≤ A.read x := by
  induction ha with
  | single hp => exact hu _ hp
  | mix hq hq' _ _ ih₀ ih₁ => exact plane_blend hq hq' ih₀ ih₁
  | cap _ hn ih => exact le_trans ih (plane_cap hx hn)


theorem left_charge {r z : Rat} (he : Edge A B r z A.l u B.l B.r) (hy : y.nn) :
    ofRat r * B.read y ≤ ofRat r * B.a + A.b*y.c +
      2*A.l*(ofRat (piece z)*y.e) + u*(y.c+leftDebit z y) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := he
  obtain ⟨g₁,g₂,g₃,g₄⟩ := hy
  have := mul_le_right h₁ g₁
  have := mul_le_right h₂ g₂
  have := mul_le_right h₃ g₃
  have := mul_le_right h₄ g₄
  unfold Plane.read leftDebit;grind

theorem right_charge {r z : Rat} (he : Edge A B r z A.r u B.r B.l) (hy : y.nn) :
    ofRat r * B.read y ≤ ofRat r * B.a + A.b*y.c +
      2*A.r*(ofRat (piece z)*y.e) + u*(y.c+rightDebit z y) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := he
  obtain ⟨g₁,g₂,g₃,g₄⟩ := hy
  have := mul_le_right h₁ g₁
  have := mul_le_right h₂ g₂
  have := mul_le_right h₃ g₄
  have := mul_le_right h₄ g₃
  unfold Plane.read rightDebit;grind

theorem contract (ht : Transition R h p δ A B C u) (ha : A.positive)
    (hb : Budget R p δ x y z) :
    ofRat h.rate * B.read y + ofRat h.reflect.rate * C.read z ≤
    2*A.read x + ofRat (tolerance R) := by
  obtain ⟨hu,hl,hr,hv⟩ := ht
  have ht₀ := left_charge hl hb.lo.1
  have ht₁ := right_charge hr hb.hi.1
  have hq := mul_le_left hb.cost ha.1
  have hc := mul_le_left hb.pay hu
  rw [← hb.low] at ht₀
  rw [← hb.high] at ht₁
  unfold Plane.read at ht₀ ht₁ ⊢
  rw [hb.split]; grind

end VariableTree.Analysis
