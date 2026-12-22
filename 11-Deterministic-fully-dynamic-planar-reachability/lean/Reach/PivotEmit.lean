module
public import Reach.PivotRecord

@[expose] public section

/-! Constructing the optional pivot record and a one-column leaf record, including the empty row case. -/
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

theorem make_emit (q : Quick Γ l) (h : Access Γ pos) (u : Quick Γ n) (r : Quick Γ v)
    (k : Quick Γ (fun i => vector (v i))) (a : Quick Γ s)
    (d : ∀ i, Ordered (n i) (v i)) :
    Makes Γ (fun i => bundle (v i) (emit (l i) (pos i) (n i) (v i) (s i)))
      (fun i => (l i).length + (v i).length) := by
  apply a.optionCases
  · intro J Δ π p e
    have t := (p.get r).map (m:=fun _ x => (x,(none : Publish.Range)))
      (fun _ _ _ _ _ w => w.pair (missing _))
    have z := ((empty Δ (X:=Nat)).cost _).pair (((constant _ 0).cost _).pair t)
    exact (z.relax (b:=fun j => (l (π j)).length + (v (π j)).length)
      (fun _ => Nat.le_add_left ..)).congr (by intro j; rw [e]; rfl)
  intro J Δ π x p e t
  exact (make_draft (p.get q) (pos:=fun j => pos (π j)) (h.get p) (p.get u) (p.get r)
    (read_point (p.get k) t) (fun _ => d _)).congr (by intro i; rw [e]; rfl)

theorem single_list (l pos v i) :
    bundle v (Brush.single l pos v i) =
    ([i],i,v.map fun x => (x, if ((behind l (allAt pos [i])).get (pos x)).isSome
      then some (0,0) else none)) := by
  simp only [bundle,Brush.single,behind_eq _ (startsAt ..)]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  apply List.map_congr_left
  intro x m
  rw [save_eq,ite_eq_left m]

theorem make_single (q : Quick Γ l) (h : Access Γ pos) (r : Quick Γ v) (w : Quick Γ x) :
    Makes Γ (fun i => bundle (v i) (Brush.single (l i) (pos i) (v i) (x i)))
      (fun i => (l i).length + (v i).length) := by
  simp only [single_list]
  have y : Quick Γ (fun i => allAt (pos i) [x i]) :=
    ((constant _ 0).pair (h.atArg w)).cons (empty _)
  apply ((make_behind q y).slow (b:=fun i => (l i).length + (v i).length)
    (Soft.point (by intro i; simp [allAt]))).join
  intro J Δ π p t
  have z := p.get w
  refine ((z.cons (empty _)).cost _).pair ((z.cost _).pair ?_)
  exact ((p.get r).map (m:=fun i x' => (x',if
    ((behind (l (π i)) (allAt (pos (π i)) [x (π i)])).get (pos (π i) x')).isSome
    then some (0,0) else none)) (fun _ _ _ b _ a =>
      a.pair (((b.get t).get (h _ _ _ (p.compose b) a)).isSome.only
        ((constant _ 0).pair (constant _ 0))))).relax (fun _ => Nat.le_add_left ..)

end Reach.Sweeps
