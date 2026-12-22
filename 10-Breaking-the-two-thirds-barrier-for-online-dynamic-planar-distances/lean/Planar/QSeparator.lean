module
public import Planar.QHeavy
public import Planar.QAugment

@[expose] public section

namespace Planar.QCircuit.Layout
open Planar.Target

variable {V D F : Type} {A : Layout V D} {face : D → F} {n h f t : Nat}
  {a : A.Tree} {s : Stripe a face} {P Q : F → Prop} {e : D}

theorem saved (s : Stripe a face) (I : Index F f) (w : F → Nat)
    (left : Light I w s.bottom) (right : Light I w s.top)
    (l : I.weight w ≤ 4*I.mass w P) :
    I.weight w ≤ 12*I.mass w (s.trim P) := by
  have cover : ∀ v, P v → s.trim P v ∨ (s.bottom v ∨ s.top v) := by
    intro v p
    by_cases k : s.core v
    · exact .inl ⟨k,p⟩
    · exact .inr (Classical.byContradiction fun no =>
        k ⟨fun a => no (.inl a),fun b => no (.inr b)⟩)
  have one := I.join w cover
  have two := I.join w (P:=fun x => s.bottom x ∨ s.top x)
    (Q:=s.bottom) (R:=s.top) (fun _ h => h)
  unfold Light at *
  omega

theorem short_cycle (G : A.Sphere face n h f) (tri : A.Tri) (simple : A.Loopless)
    (w : F → Nat) (pos : 0 < G.faces.weight w) (c : Cycle a face P e)
    (bal : Balanced G.faces w 4 P) (pt : 0 < t) (gt : h ≤ t*t) :
    ∃ B, Short G w (10*t+2) B := by
  rcases choose_zones G tri simple w pos c pt gt with alt|⟨s,b,l,r,q,u,z⟩
  · exact alt
  have p := saved s G.faces w l r bal.1
  have v := saved s G.faces w l r bal.2
  obtain ⟨x,hx,g⟩ := G.faces.nonempty w (P:=s.trim P) (by omega)
  obtain ⟨y,hy,d⟩ := G.faces.nonempty w (P:=s.trim (Neg P)) (by omega)
  obtain ⟨B,bond,sub,eq⟩ := c.trim b G hx hy g d
  have lim := c.length b sub G.darts
  refine ⟨B,bond,⟨?_,?_⟩,by omega⟩
  · exact Nat.le_trans p (Nat.mul_le_mul_left 12
      (G.faces.mono w (fun x h => Eq.mpr (eq x h.1) h.2)))
  · exact Nat.le_trans v (Nat.mul_le_mul_left 12
      (G.faces.mono w (fun x h p => h.2 (Eq.mp (eq x h.1) p))))

/-- The square of the dyadic side lies between the dart count and
    four times the dart count (when positive). -/
def side (h : Nat) := 2^((h.log2+2)/2)

theorem side_bounds (h : Nat) :
    0 < side h ∧ h ≤ side h*side h ∧ side h*side h ≤ 4*max 1 h := by
  unfold side
  refine ⟨Nat.two_pow_pos _,?_⟩
  rw [←Nat.pow_add]
  by_cases zero : h = 0
  · subst h; rw [Nat.log2_zero]; decide
  have lo : h < 2^(h.log2+1) := Nat.lt_log2_self
  have hi := Nat.log2_self_le zero
  constructor
  · exact Nat.le_trans (Nat.le_of_lt lo) (Nat.pow_le_pow_right (by decide) (by omega))
  · have u : (h.log2+2)/2+(h.log2+2)/2 ≤ h.log2+2 := by omega
    refine Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) u) ?_
    rw [Nat.pow_add,Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.le_trans hi (Nat.le_max_right _ _))

/-- Weighted separator for a loopless triangulated combinatorial
    sphere. Both colors are connected in the dual. The length counts
    both directions of every boundary edge. -/
theorem separator (G : A.Sphere face n h f) (tri : A.Tri) (simple : A.Loopless)
    (w : F → Nat) (pos : 0 < G.faces.weight w)
    (small : ∀ x, 4*w x ≤ G.faces.weight w) :
    ∃ B, Short G w (10*side h+2) B := by
  have yes : 0 < G.faces.mass w (fun _ => True) := by rwa [G.faces.all_mass]
  obtain ⟨v,_⟩ := G.faces.nonempty w yes
  obtain ⟨d,_⟩ := G.regions.full v
  obtain ⟨a,P,e,c,b⟩ := balanced_cycle G tri simple w pos small (A.vertex d) v
  exact short_cycle G tri simple w pos c b (side_bounds h).1 (side_bounds h).2.1

theorem first {n m k : Nat} (g : Map n m k) (ok : spherical g)
    (G : (QAugment.plane g ok).Sphere (QAugment.region g)
      (9*(m+k)+2) (54*(m+k)) (18*(m+k)))
    (w : QSplit.Part (QAugment.Corner (m+k)) → Nat) (pos : 0 < G.faces.weight w)
    (small : ∀ x, 4*w x ≤ G.faces.weight w) :
    ∃ B, Short G w (10*side (54*(m+k))+2) B :=
  separator G (fun d => (QAugment.triangular g ok d).1)
    (QAugment.simple g ok).1 _ pos small

end Planar.QCircuit.Layout
