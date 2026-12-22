module
public import Reach.RailFortify

@[expose] public section

/-! Assembling the ordinary search network in time linear up to logarithms in the explicit incidence count. -/
namespace Reach.Relay
open Alg Sweeps Signs Contours Promote Flux Tape
variable {X E F : Type} {p : Ends Nat E} {d : Ends F E} {r : Dart E → Dart E}
  {a : Signal Nat} {A : X → Signal Nat} {D : PredV (Dart E)}
  {T U : PredV Nat} {G C Z : Rel Nat} {K : X → Rel Nat} {H : X → PredV Nat}
  {l : List Arc} {x y i j : Nat} {B : List Nat} {W : Mesh} {M : Hub.Wiring}
open Word
variable {I J K : Type} {Γ : Env I} {Δ : Env J} {Ω : Env K} {π : J → I}
  {l : I → List Arc} {v : I → List Entry} {n a b : I → Nat}

def weight (e : Entry) := Sweeps.length e.1 + Hub.volume e.2
def cost (l : List Arc) (v : List Entry) := l.length + Alg.tally weight v

theorem wire_length (v : List Entry) : (wiresOf v).length = 2*v.length := by
  induction v with
  | nil => rfl
  | cons e l ih => simp only [wiresOf,wires,List.flatMap_cons,List.length_append,List.length_cons,
      List.length_nil] at *; omega

theorem wire_total (v : List Entry) :
    Alg.tally Sweeps.length (wiresOf v) ≤ 2*Alg.tally weight v := by
  induction v with
  | nil => exact Nat.le_refl _
  | cons e l ih =>
    rw [wiresOf,List.flatMap_cons,tally_append,tally_cons]
    simp only [wires,tally_cons,tally_nil,weight,Sweeps.length,wiresOf] at *
    omega

theorem linear (l : List Arc) (v : List Entry) :
    Sockets.work l (wiresOf v) ≤ 2*cost l v := by
  have := wire_total v
  unfold Sockets.work cost; omega

theorem net_size (l : List Arc) (v : List Entry) :
    (network l v).length ≤ 2*cost l v := by
  rw [network,forget,List.length_map]
  exact Nat.le_trans (Sockets.size_assemble ..) (linear ..)

theorem make_wires (q : Quick Γ v) :
    Makes Γ (fun i => wiresOf (v i)) (fun i => (v i).length) := by
  apply q.flatThin (op:=fun _ => wires)
  intro J Δ π x p _ t
  exact ⟨t.first.cons ((t.second.pair t.second).cons (Alg.empty _)),tinyConst _ 2⟩

theorem make_network (w : Quick Γ l) (q : Quick Γ v)
    (s : bounded Γ.size (fun i => (v i).length)) :
    Makes Γ (fun i => network (l i) (v i)) (fun i => cost (l i) (v i)) := by
  apply ((make_wires q).relax (b:=fun i => cost (l i) (v i))
    (fun _ => Nat.le_trans (tally_length ..) (Nat.le_add_left ..))).join
  intro J Δ π p t
  have u := (constant Δ 2).bound.mul (p.small s)
  apply ((Sockets.make_assemble (p.get w) t (u.le (by intro; rw [wire_length]; exact Nat.le_refl _))).slow
    (Rails.size_soft 2 (fun _ => linear ..))).join
  intro K Ω ρ z f
  exact (make_forget f).slow (Rails.size_soft 2 (fun _ =>
    Nat.le_trans (Sockets.size_assemble ..) (linear ..)))

end Reach.Relay
