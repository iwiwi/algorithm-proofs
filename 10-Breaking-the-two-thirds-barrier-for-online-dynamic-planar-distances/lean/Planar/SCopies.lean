module
public import Planar.SWeighted

@[expose] public section

noncomputable section
namespace Planar.SCPU
open QCircuit Credit QBox QPiece
open scoped Classical

namespace Rect
variable {V T : Type} (w : V → Nat)
def copies (r : Rect T V) := total w r.row + total w r.col

theorem axis_total (x : Nat → V) (X : List Nat) :
    total w (axis x X) = total (fun i => w (x i)) X := by
  rw [axis,total_map]
  exact total_perm (List.mergeSort_perm ..) _

theorem carve_copies (t : T) (x y : Nat → V) (Z : List Box) :
    total (copies w) (carve t x y Z) ≤
      total (Weigh.measure (fun i => w (x i)) (fun i => w (y i))) Z := by
  apply Nat.le_trans (total_cut ..)
  rw [total_map];apply Nat.le_of_eq
  simp only [copies,fromBox,axis_total];rfl
end Rect

theorem Atlas.weigh {p : Piece} (a : Atlas p) (j : p.F) (L : List p.V)
    (h : ∀ x ∈ L, p.active x) (w : p.V → Nat) :
    total (fun i => w ((a.line j).point i)) (a.offsets L j) ≤ total w L := by
  rw [Atlas.offsets,total_map]
  apply Nat.le_trans _ (total_cut L (a.on j) w)
  apply total_le
  intro x m
  obtain ⟨v,rfl⟩ := (a.part_iff L j x).mp m
  rw [(a.place x (h x v)).2.2];exact Nat.le_refl _

namespace Pane
variable (b : Pane) (L : List b.p.V) (h : ∀ x ∈ L, b.p.active x) (w : b.p.V → Nat)
include h in
theorem share (j k : b.p.F) :
    total (Rect.copies w) (b.cross L j k) ≤ 12*(b.p.h.log2+2)*total w L := by
  unfold cross;split
  · apply Nat.le_trans (Rect.carve_copies ..)
    apply Nat.le_trans (Weigh.halves_cost ..)
    have v := QFast.log_mono (show b.p.rim j ≤ b.p.h from b.p.G.darts.bound _)
    rw [←Nat.mul_assoc]
    exact Nat.mul_le_mul (by unfold depth;omega) (b.a.weigh _ _ h _)
  · rename_i n
    apply Nat.le_trans (Rect.carve_copies ..)
    apply Nat.le_trans (Weigh.band _ _ (b.data j k h (fun e => n (congrArg _ e))) (b.a.valid k h).block)
    have v := QFast.log_mono (show b.p.rim k ≤ b.p.h from b.p.G.darts.bound _)
    have p := Nat.mul_le_mul (show 6*(depth (b.p.rim k)+1) ≤ 6*(b.p.h.log2+2)
      by unfold depth;omega) (Nat.add_le_add (b.a.weigh j L h w) (b.a.weigh k L h w))
    rw [←Nat.two_mul,←Nat.mul_assoc] at p
    exact Nat.le_trans p (Nat.mul_le_mul_right _ (by omega))

def fanout := 12*(b.p.h.log2+2)*b.a.holes.length*b.a.holes.length

include h in
theorem weighed :
    total (Rect.copies w) (b.tiling L) ≤ b.fanout*total w L := by
  unfold tiling along
  simp only [total_flat]
  have r := total_bound b.a.holes (fun j _ => total_bound b.a.holes
    (fun k _ => b.share L h w j k))
  apply Nat.le_trans r
  apply Nat.le_of_eq;unfold fanout;ac_rfl

theorem copies (v : b.p.V) :
    total (Rect.copies (fun x => if x = v then 1 else 0)) (b.tiling b.a.marks) ≤ b.fanout := by
  apply Nat.le_trans (b.weighed _ (fun x => (b.a.active x).mp) _)
  have u := total_pick _ b.a.unique (fun _ => 1) (P:=fun x => x = v)
    (fun _ _ a e => a.trans e.symm) (fun _ _ => Nat.le_refl _)
  exact Nat.le_trans (Nat.mul_le_mul_left _ u) (Nat.le_of_eq (Nat.mul_one _))

end Pane

end Planar.SCPU
