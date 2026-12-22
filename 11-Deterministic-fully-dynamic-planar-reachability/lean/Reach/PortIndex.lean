module
public import Reach.Subcubic

@[expose] public section

/-! Verified static archive in terms of the original vertex count
of a simple sphere map. The charges are in the table model. -/
namespace Reach.Ports
open Flux Tape Thirds Model Cost
variable {V F E : Type} {m n d b c t : Nat} {G : Rel V}

theorem log_rescale (l : m ≤ 6*n) : logScale m ≤ 4*logScale n := by
  have cap : m+2 < 2^((n+2).log2+1+3) := by
    rw [Nat.pow_add]; have := Nat.lt_log2_self (n := n+2); omega
  have := (Nat.log2_lt (n := m+2) (by omega)).mpr cap
  unfold logScale; omega

theorem rescale (l : m ≤ 6*n) (pos : 0 < b) (h : bound m 1 b c d t) :
    bound n 1 b (c*4^d*6) d t := by
  have z := Nat.mul_le_mul_left c (Nat.pow_le_pow_left (log_rescale l) d)
  rw [Nat.mul_pow,← Nat.mul_assoc] at z
  have u : 6 ≤ 6^b := by simpa using (Nat.pow_le_pow_right (n := 6) (i := 1) (by decide) pos)
  have r : m+2 ≤ 6^b * (n+2) :=
    Nat.le_trans (show _ ≤ 6*(n+2) by omega) (Nat.mul_le_mul_right _ u)
  unfold bound at h ⊢
  rw [Nat.pow_one] at h ⊢
  refine Nat.le_trans h (Nat.le_trans (Nat.mul_le_mul (Nat.pow_le_pow_left z b) r) ?_)
  rw [← Nat.mul_assoc,← Nat.mul_pow,Nat.mul_right_comm (c * 4^d)]
  exact Nat.le_refl _

theorem radius_rescale (l : m ≤ 6*n) : radius m ≤ 5*radius n := by
  have z := (square n).1
  have k := (square m).2
  apply Classical.byContradiction
  intro g
  have := Nat.pow_le_pow_left (Nat.le_of_lt (Nat.lt_of_not_ge g)) 2
  rw [Nat.mul_pow] at this
  omega

def Served (a : Subcubic G n) :=
  ∃ (w : Nat) (R : Panel (Pins a.q a.vs a.es) (side a.c) (rot a.s) (rails a.es))
    (h : Archive (atEdge (Pins a.q a.vs a.es) (enable a.dir)) (range a.vs a.es) w R),
    w ≤ 65*radius n ∧ h.height ≤ 24*logScale n ∧ h.nodes + 1 ≤ 12*n ∧
    bound n 1 1 (5042100*4^3*6) 3 h.payload ∧
    ∀ x y,
      let src := source (Pins a.q a.vs a.es) (enable a.dir)
      let key := Ref a.vs a.es ∘ a.rep
      bound n 1 2 (2400000000*4^4*6) 4 (h.service src (key x) (key y)) ∧
      (h.evaluate src (key x) (key y) = true ↔ Path G x y)

theorem Subcubic.serve (a : Subcubic G n) : Served a := by
  obtain ⟨w,R,h,width,high,nodes,space,query⟩ :=
    Thirds.index a.map a.order a.proper a.all a.sub a.dir
  have r := radius_rescale a.small
  have lg := log_rescale a.small
  have u := Contours.lg_mono (Nat.le_add_right a.vs.length 2)
  have count := a.small
  refine ⟨_,R,h,by omega,by unfold logScale at *; omega,by omega,
    rescale count (by decide) space,?_⟩
  intro x y
  have ans := query (a.rep x) (a.rep y)
  exact ⟨rescale count (by decide) ans.1,ans.2.trans (a.cert.iff _ _).symm⟩

theorem index [DecidableEq V] [DecidableEq F] [DecidableEq E]
    {p : Ends V E} {d : Ends F E} {r : Dart E → Dart E}
    {L : List E} {U : List V} {W : List F}
    (s : Simple p) (o : Orders p d r) (map : Sphere p d L U W)
    (all : ∀ e, e ∈ L) (b : Signal (Dart E)) :
    ∃ a : Subcubic (graphOf p b) U.length, Served a := by
  obtain ⟨a⟩ := reduce s o map all b
  exact ⟨a,a.serve⟩

end Reach.Ports
