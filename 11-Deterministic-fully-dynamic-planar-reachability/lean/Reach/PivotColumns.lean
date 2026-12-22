module
public import Reach.PivotChoice

@[expose] public section

/-! The four sector sweeps each charge the current subsequence and its graph once, with logarithmic-cost table accesses. -/
namespace Reach.Sweeps
open Alg Contours Signs Gap Same Prune Publish Brush
variable {n i j k p x y z a b d : Nat} {A B : Wave.Arcs} {H : Rel Nat}
  {pos : Nat → Nat} {l : List Arc} {v w : List Nat} {c : Frame Nat} {T : PredV Nat}
  {E : Net Nat} {s t : Sheet Nat} {u : Bool}
open Word
variable {I J K : Type} {Γ : Env I} {Δ : Env J} {Ω : Env K} {π : J → I} {ρ : K → J}
  {l : I → List Arc} {v w : I → List Nat} {A B : I → Wave.Arcs}
  {p x y z a b n m : I → Nat} {Q : I → Tree Nat} {D : I → PairTable}
  {s t : I → Option Nat} {u : I → Bool}
variable {pos : I → Nat → Nat} {F G : I → Column}
  {d e : I → Hit} {r q : I → Option Hit} {o : I → Choice}

def column (l : List Arc) (pos : Nat → Nat) (v : List Nat) (a b : Nat) :=
  behind l (seed pos v a b)

theorem fast_local (h : Access Γ pos) (d : Quick Γ (fun i => vector (v i))) :
    Access Γ (fun i => localPos (pos i) (v i)) :=
  fun _ _ _ p z => h _ _ _ p (read_point (p.get d) z)

theorem make_seed (h : Access Γ pos) (d : Quick Γ (fun i => vector (v i)))
    (m : Quick Γ (fun i => (v i).length)) (l : Quick Γ a) (s : Quick Γ b) :
    Makes Γ (fun i => seed (pos i) (v i) (a i) (b i)) (fun i => (v i).length) := by
  apply m.range.join
  intro J Δ π p g
  exact (g.chooseMap (p:=fun j x => decide (a (π j) ≤ x ∧ x < b (π j)))
    (m:=fun j x => (x,localPos (pos (π j)) (v (π j)) x))
    (fun _ _ _ r _ z => (((r.get (p.get l)).le z).both (z.lt (r.get (p.get s)))).congr
      (by intro i; apply Bool.eq_iff_iff.mpr; simp))
    (fun _ _ _ r _ z => z.pair (fast_local h d _ _ _ (p.compose r) z))).relax
      (by intro i; simp)

theorem make_column (q : Quick Γ l) (h : Access Γ pos) (d : Quick Γ (fun i => vector (v i)))
    (m : Quick Γ (fun i => (v i).length)) (u : Quick Γ a) (s : Quick Γ b) :
    Makes Γ (fun i => column (l i) (pos i) (v i) (a i) (b i))
      (fun i => (l i).length + (v i).length) := by
  apply ((make_seed h d m u s).relax (b:=fun i => (l i).length + (v i).length)
    (fun _ => Nat.le_add_left ..)).join
  intro J Δ π p z
  exact (make_behind (p.get q) z).relax (fun _ => Nat.add_le_add_left (seed_count ..) _)

theorem access_sector (h : Access Γ pos) (d : Quick Γ (fun i => vector (v i)))
    (w : Quick Γ (fun i => column (l i) (pos i) (v i) (a i) (b i))) :
    Access Γ (fun i => sector (l i) (pos i) (v i) (a i) (b i)) := by
  intro J Δ π z p e
  exact ((p.get w).get (fast_local h d _ _ _ p e)).congr
    (by intro j; rw [column,behind_eq _ (seed_order ..)]; rfl)

end Reach.Sweeps
