module
public import Reach.BetweenRun

@[expose] public section

/-! The exact projected terminal relation. The work includes all input arcs while the retained size depends only on the contours. -/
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
variable {c : I → Frame Nat} {E : I → Net Nat} {T : I → PredV Nat}

def plainW (c : Frame Nat) (l : List Arc) :=
  let diag u := within (c.len u) (c.port u) l
  Hub.plus (Hub.plus (diag false) (between c l true)) (Hub.plus (between c l false) (diag true))

theorem make_plainW (q : Quick Γ l) (h : Nav Γ c)
    (d : ∀ i, Drawn (c i) (T i) (E i)) (z : ∀ i, Cert (E i) (graph (l i)) (T i)) :
    Hub.Stored Γ (fun i => plainW (c i) (l i))
      (fun i => budget (c i) (l i)) (fun i => total (c i)) := by
  have p (u : Bool) : Hub.Stored Γ
      (fun i => within ((c i).len u) ((c i).port u) (l i))
      (fun i => budget (c i) (l i)) (fun i => total (c i)) :=
    (make_within q (pos:=fun i => (c i).port u) (h.visit u) (h.size u)
      (fun i => Code.sourceRows (d i) (z i) _)).budget
      (Soft.point (fun _ => Nat.le_succ_of_le (Nat.add_le_add_left (each_part ..) _)))
      (Soft.point (fun _ => Nat.le_succ_of_le (each_part ..)))
  have w : Soft Γ (fun i => total (c i)) (fun i => budget (c i) (l i)) :=
    Soft.point (fun _ => Nat.le_succ_of_le (Nat.le_add_left ..))
  exact ((p false).plus (make_between q h true) w).plus
    ((make_between q h false).plus (p true) w) w

end Reach.Sweeps
