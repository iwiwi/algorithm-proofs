module
public import Reach.SweepTables

@[expose] public section

/-! Charged priority sweeps on signed arc lists. Transposition, seed creation and table lookups are included. -/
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

theorem make_invert (h : Quick Γ A) :
    Makes Γ (fun i => invert (A i)) (fun i => (A i).length) :=
  h.map (m:=fun _ => Prod.swap) (fun _ _ _ _ _ z => z.second.pair z.first)

theorem make_forget (q : Quick Γ l) :
    Makes Γ (fun i => forget (l i)) (fun i => (l i).length) :=
  q.map (m:=fun _ (a : Arc) => (a.1,a.2.1)) (fun _ _ _ _ _ z => z.first.pair z.second.first)

theorem make_paint (h : Quick Γ A) (w : Quick Γ B) :
    Makes Γ (fun i => paint (A i) (B i)) (fun i => (A i).length + (B i).length) := by
  apply ((make_invert w).relax (b:=fun i => (A i).length + (B i).length)
    (fun _ => Nat.le_add_left ..)).join
  intro J Δ π p z
  exact ((p.get h).search z).relax (by intro i; simp [invert])

theorem make_ahead (q : Quick Γ l) (a : Quick Γ A) :
    Makes Γ (fun i => ahead (l i) (A i)) (fun i => (l i).length + (A i).length) := by
  apply ((make_forget q).relax (b:=fun i => (l i).length + (A i).length)
    (fun _ => Nat.le_add_right ..)).join
  intro J Δ π p z
  exact (make_paint z (p.get a)).relax (by intro i; simp [forget])

theorem make_behind (q : Quick Γ l) (a : Quick Γ A) :
    Makes Γ (fun i => behind (l i) (A i)) (fun i => (l i).length + (A i).length) := by
  let M i := (l i).length + (A i).length
  apply ((make_forget q).relax (b:=M) (fun _ => Nat.le_add_right ..)).join
  intro J Δ π p z
  apply ((make_invert z).relax (b:=fun j => M (π j))
    (by intro j; simp [M,forget])).join
  intro K Ω ρ k u
  exact (make_paint u (k.get (p.get a))).relax (by intro i; simp [invert,forget,M])

theorem make_reached (q : Quick Γ l) (t : Quick Γ x) :
    Makes Γ (fun i => reached (l i) (x i)) (fun i => (l i).length) := by
  apply (make_forget q).join
  intro J Δ π p z
  exact (z.search (((p.get t).pair (flag _ true)).cons (empty _))).slow
    (Soft.point fun _ => by simp [forget])

end Reach.Sweeps
