module

public import Lift.Orient

/-! # The unscaled numerical hypothesis -/
@[expose] public section

namespace VariableTree.Analysis

open DarbouxLog QReal SubtreeBudgetLog SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit SubtreeBudgetComb SubtreeBudgetProb Profiles Profiles.Sampling

namespace Strip

/-- The ranges and zero price available in the interpolated grid.
The intercept is measured in units of U, the other coordinates
are b,g,k₀,k₁ before any factors of P, H or ln 2. -/
structure Rows (T : Family) : Prop where
  range : ∀ h p, 0<p → p≤1/2 → ∀ A, T h p A →
    A.positive ∧ 1≤ofRat ((2^42:Nat):Rat)*A.a
  zero : ∀ h p, 0<p → p≤1/2 → ∃ a, a≤8 ∧ T h p (flat a)

def component (A : Plane) (right : Bool) : QReal := if right then A.r else A.l

/-- One averaged row and its two conversion factors. A premium allows
the three last prices to be replaced by zero, as in the optional fee
of the numerical lemma. -/
structure Offer where
  row : Plane
  weight : QReal
  F : QReal
  premium : QReal
  pay : Bool

def Offer.used (o : Offer) : Plane :=
  if o.pay then ⟨o.row.a,o.row.b,0,0,0⟩ else o.row

def Offer.cost (o : Offer) (m : Rat) :=
  ofRat m*o.weight*(o.row.a+o.premium)

def Offer.charge (o : Offer) (q : Rat) (w : Units) :=
  if o.pay then w.D (light q)*ofRat (light q)*
    (ln 2*o.row.g+ofRat (1/2)*(o.row.l+o.row.r)) else 0

def Offer.scaled (o : Offer) (q : Rat) (w : Units) :=
  if o.pay then (convert w q o.row).cap q else convert w q o.row

def rhoQ := ofRat History.rho

/-- The child conditions in Lemma 5.1. For a constant child use a
zero row, weight and F. For a nonconstant child the exchange inequality
can be met with equality. Here ln(bend z) = (ln 2) λ and 2 piece(z) =
z/(1+z). -/
structure Quote (w : Units) (T : Family) (p : Rat) (A : Plane) (u : QReal)
    (side : Bool) (h : History) (m q z : Rat) (o : Offer) : Prop where
  rows : Mixture T h q o.row
  weight : 2*o.weight*w.P p = w.P (light q)
  exchange : o.F*w.D (light q) ≤ w.D p
  fee : w.P (light q)*o.premium = o.charge q w
  b : ofRat m*o.used.b ≤ o.F*(rhoQ*A.b+u)
  g : ofRat m*(ln 2*o.used.g) ≤
    o.F*(u*ln (bend z)+2*rhoQ*component A side*ofRat (piece z))
  same : ofRat m*component o.used side ≤ o.F*(u*ofRat z)
  other : ofRat m*component o.used (!side) ≤ o.F*(u*ofRat (shape z))

noncomputable def charge (p d : Rat) : QReal :=
  2*(HRat p - IRat p d - ofRat d*ln 2) + ofRat (d*(2-d/(1-p)-d/p)/64)

/-- The value inequality is needed only for the chosen parent entry.
The minimum over g in the paper implies it for every such entry.
The symbol invH stands for the reciprocal of H at the parent. -/
structure Exchange (w : Units) (T : Family) (h : History) (p d : Rat) (A : Plane)
    (invH u : QReal) (B C : Offer) : Prop where
  inverse : invH * HRat p = 1
  nn : 0≤u
  cap : u≤9
  left : Quote w T p A u false h.lower h.weight (p-d) (d/(1-p)) B
  right : Quote w T p A u true h.upper h.reflect.weight (p+d) (d/p) C
  value : 2*(B.cost h.weight+C.cost h.reflect.weight)+u*charge p d*invH ≤
    2*rhoQ*(A.a + A.g*ln 2*ofRat d*invH + A.b*IRat p d*invH)

/-- The only hypotheses on the numerical witness. All arguments of
the table and of the split test are rational. The values of the
coefficients and the mixing probabilities can be real. -/
structure Grid (w : Units) (T : Family) : Prop extends Rows T where
  check : ∀ h p, 0<p → p≤1/2 → ∀ A, T h p A → ∀ d, 0≤d → d≤p →
    ∃ invH u B C, Exchange w T h p d A invH u B C

end Strip

end VariableTree.Analysis
