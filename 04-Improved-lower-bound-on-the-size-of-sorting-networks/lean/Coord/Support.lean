module

public import Coord.Relations

/-!
# Upper lines for the old credits

For a closed axis interval take a supporting segment of h. Check both
endpoints with the SAME supporting line and in the SAME linear piece of
the correction term. Its affine combination then bounds the entire axis.
The supporting line is obtained by descending the actual price tree.
-/

@[expose] public section
namespace Cells
open Polygon SplineCore SplineBridge SplinePotential

def B : Nat := 13000000000
def loc (n : Nat) : Rat := (n : Rat) / 13000000000
def cost (n : Nat) : Rat := (n : Rat) / 1000000000

def segment : HTree → Nat → Seg
  | .leaf a b y z d, _ => (a,b,y,z,d)
  | .node t l r, x => if x < t then segment l x else segment r x

theorem segment_mem (t : HTree) (x : Nat) : segment t x ∈ t.toSegs := by
  induction t with
  | leaf => simp [segment,HTree.toSegs]
  | node i l r hl hr =>
    simp only [segment,HTree.toSegs,List.mem_append]
    split
    · exact Or.inl hl
    · exact Or.inr hr

def top (k : Kind) (s : Seg) (x : Rat) :=
  ((k.weight : Rat) / 2) * segLine s (k.norm x) + linear k.entry k.m (k.coord x)

theorem top_ge {k : Kind} {s : Seg} (hs : s ∈ hTree.toSegs) {x : Rat} (hx : unit (k.norm x)) :
    k.price x ≤ top k s x := by
  have h := Rat.mul_le_mul_of_nonneg_left (h_le_segLine hx.1 hx.2 hs) k.wt_bound.1
  unfold Kind.price top; grind

theorem top_aff {k : Kind} {s : Seg} {i : Nat} {a b t : Rat}
    (ha : slice k.m i (k.coord a)) (hb : slice k.m i (k.coord b)) (ht : unit t) :
    top k s (mix t a b) = mix t (top k s a) (top k s b) := by
  have e : segLine s (mix t (k.norm a) (k.norm b)) = mix t (segLine s (k.norm a)) (segLine s (k.norm b)) :=
    segLine_affine _ _ _ _
  unfold top; rw [Kind.norm_aff,Kind.coord_aff,e,linear_affine ha hb ht]; unfold mix; grind

def supports (k : Kind) (s : Seg) (i : Nat) (x y : Rat) : Prop :=
  unit (k.norm x) ∧ slice k.m i (k.coord x) ∧ top k s x ≤ y

theorem support_bounds {k : Kind} {s : Seg} (hs : s ∈ hTree.toSegs) {i : Nat} {a : Axis}
    (ha : supports k s i a.a a.l) (hb : supports k s i a.b a.r) : a.bounds k.price := by
  intro t ht
  have hx : unit (k.norm (a.x t)) := by
    rw [Axis.x,Kind.norm_aff]
    exact mix_unit ht ha.1 hb.1
  apply Rat.le_trans (top_ge hs hx)
  rw [Axis.x,top_aff ha.2.1 hb.2.1 ht]
  exact mix_mono ht ha.2.2 hb.2.2

/-- Bounds in the table are in units of 10^(-9). The supporting segment
may be extrapolated, so we compare two sums without signed subtraction. -/
def supportTest (k : Kind) (s : Seg) (i x y : Nat) : Bool :=
  let (a,b,f,g,m) := s
  let T := k.span * B
  let Z := 1000*x - k.offset * B
  let W := k.m*Z
  let L := 2*Sh*D
  let M := k.weight*1000000000*m
  i < k.m && k.offset*B ≤ 1000*x && Z ≤ T &&
  i*T ≤ W && W ≤ (i+1)*T &&
  M*(f*b*T+g*Z*D) + L*(k.height i*((i+1)*T-W)+k.height (i+1)*(W-i*T))
    ≤ M*(f*Z*D+g*a*T) + L*y*T

private theorem normalized {k : Kind} {x : Nat} (hx : k.offset*B ≤ 1000*x) :
    k.norm (loc x) * ((k.span*B : Nat) : Rat) = ((1000*x-k.offset*B : Nat) : Rat) := by
  have hn := k.span_pos
  unfold Kind.norm loc
  rw [SplineCore.rat_natCast_sub hx,Rat.natCast_mul,← Rat.mul_assoc,Rat.div_mul_cancel (by grind)]
  simp only [Rat.natCast_mul,B]; grind

private theorem rescale (k : Kind) (a b f g m i y : Nat) (t z : Rat)
    (ht : 0 < t) (x : Rat) (hx : k.norm x * t = z)
    (h : (k.weight : Rat)*1000000000*m*(f*(b:Rat)*t+g*z*D)
         + 2*Sh*D*(k.height i*(((i:Rat)+1)*t-k.m*z)+k.height (i+1)*(k.m*z-i*t))
        ≤ (k.weight : Rat)*1000000000*m*(f*z*D+g*(a:Rat)*t) + 2*Sh*D*(y:Rat)*t)
    (hs : slice k.m i (k.coord x)) :
    top k (a,b,f,g,m) x ≤ cost y := by
  apply unscale_pos (S:=2*Sh*D*1000000000*t) (by unfold Sh D; grind)
  rw [← hx] at h
  rw [top, hs.does]
  simp only [line,mix,Kind.entry,Kind.coord,segLine,cost] at *
  unfold Sh D at *
  grind

theorem supportTest_sound {k : Kind} {s : Seg} {i x y : Nat}
    (htest : supportTest k s i x y = true) : supports k s i (loc x) (cost y) := by
  rcases s with ⟨a,b,f,g,m⟩
  simp only [supportTest,Bool.and_eq_true,decide_eq_true_eq] at htest
  rcases htest with ⟨⟨⟨⟨⟨hi,hx⟩,hz⟩,hw⟩,hw'⟩,h⟩
  let T := k.span*B
  let Z := 1000*x - k.offset*B
  let W := k.m*Z
  have nt : 0 < (T : Rat) := by
    dsimp only [T]; rw [Rat.natCast_mul]; unfold B; have := k.span_pos; grind
  have he : k.norm (loc x) * (T : Rat) = (Z : Rat) := normalized hx
  have nu : unit (k.norm (loc x)) := by
    have hlo : (0 : Rat) ≤ (Z : Rat) := Rat.natCast_le_natCast.mpr (Nat.zero_le _)
    have hhi : (Z : Rat) ≤ (T : Rat) := Rat.natCast_le_natCast.mpr hz
    refine ⟨unscale_pos nt ?_, unscale_pos nt ?_⟩ <;> grind
  have sw : slice k.m i (k.coord (loc x)) := by
    have hlo : ((i*T : Nat) : Rat) ≤ (W : Rat) := Rat.natCast_le_natCast.mpr hw
    have hhi : (W : Rat) ≤ (((i+1)*T : Nat) : Rat) := Rat.natCast_le_natCast.mpr hw'
    dsimp only [W] at hlo hhi
    simp only [Rat.natCast_mul,Rat.natCast_add,cast_one] at hlo hhi
    rw [Rat.natCast_mul] at he
    refine ⟨hi,unscale_pos nt ?_,unscale_pos nt ?_⟩ <;> unfold Kind.coord <;> grind
  refine ⟨nu,sw,rescale k a b f g m i y T Z nt (loc x) he ?_ sw⟩
  have hrat := Rat.natCast_le_natCast.mpr h
  simp only [T,Z]
  simp only [Rat.natCast_add,Rat.natCast_mul,SplineCore.rat_natCast_sub hw',SplineCore.rat_natCast_sub hw] at hrat
  simp only [Rat.natCast_mul,cast_one] at hrat ⊢
  grind

end Cells
