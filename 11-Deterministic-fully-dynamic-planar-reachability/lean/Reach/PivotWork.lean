module
public import Reach.PivotColumns

@[expose] public section

/-! The full cost of Brush.pivots at a diagonal recursion node. -/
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

theorem pivot_work (q : Quick Γ l) (h : Access Γ pos)
    (d : Quick Γ (fun i => vector (v i))) (m : Quick Γ (fun i => (v i).length)) :
    Makes Γ (fun i => pivots (l i) (pos i) (v i)) (fun i => (l i).length + (v i).length) := by
  have t := m.div (constant _ 4)
  have f := (constant _ 2).mul t
  have g := (constant _ 3).mul t
  have a := make_column q h d m (constant _ 0) t
  have b := make_column q h d m t f
  have c := make_column q h d m f g
  have e := make_column q h d m g m
  apply ((a.pair b).pair (c.pair e)).join
  intro J Δ π p z
  let l' := l ∘ π
  let v' := v ∘ π
  let o j := (v' j).length
  let α j := o j / 4
  let β j := 2*α j
  let γ j := 3*α j
  have r : Access Δ (fun j => pos (π j)) := h.get p
  have s := p.get d
  exact (make_select (p.get m)
    (access_sector (l:=l') (a:=fun _ => 0) (b:=α) r s z.first.first)
    (access_sector (l:=l') (a:=α) (b:=β) r s z.first.second)
    (access_sector (l:=l') (a:=β) (b:=γ) r s z.second.first)
    (access_sector (l:=l') (a:=γ) (b:=o) r s z.second.second)).relax
      (fun _ => Nat.le_add_left ..)

theorem make_pivots (q : Quick Γ l) (h : Access Γ pos) (r : Quick Γ v)
    (k : bounded Γ.size (fun i => (v i).length)) :
    Makes Γ (fun i => pivots (l i) (pos i) (v i)) (fun i => (l i).length + (v i).length) := by
  apply (((r.vector k).pair (r.length k)).relax
    (b:=fun i => (l i).length + (v i).length) (fun _ => Nat.le_add_left ..)).join
  intro J Δ π p z
  exact pivot_work (p.get q) (pos:=fun j => pos (π j)) (h.get p) z.first z.second

end Reach.Sweeps
