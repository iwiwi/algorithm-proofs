module
public import Reach.SweepCost

@[expose] public section

/-! Computing both extrema, with absent rows distinguished from intervals starting at zero. -/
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

theorem make_down (q : Quick Γ n) (a : Quick Γ A) :
    Makes Γ (fun i => down (n i) (A i)) (fun i => (A i).length) := by
  apply a.reverse.join
  intro J Δ π p b
  exact (b.map (m:=fun j (a : Nat × Nat) => (n (π j)-a.1,a.2))
    (fun _ _ _ r _ z => ((r.get (p.get q)).sub z.first).pair z.second)).relax
    (by intro i; simp)

theorem make_both (q : Quick Γ l) (a : Quick Γ A) (k : Quick Γ n) :
    Makes Γ (fun i => both (l i) (A i) (n i)) (fun i => (l i).length + (A i).length) := by
  apply (make_behind q a).pair
  apply ((make_down k a).relax (b:=fun i => (l i).length + (A i).length)
    (fun _ => Nat.le_add_left ..)).join
  intro J Δ π p z
  exact (make_behind (p.get q) z).relax (by intro i; simp [down])

theorem fast_combine (q : Quick Γ n) (g : Quick Γ s) (h : Quick Γ t) :
    Quick Γ (fun i => combine (n i) (s i) (t i)) := by
  have a := g.getD (constant _ 0)
  have b := h.getD (constant _ 0)
  apply ((g.isSome.both h.isSome).only (a.pair (q.sub b))).congr
  intro i
  cases e : s i <;> cases f : t i <;> rfl

theorem fast_value (d : Quick Γ D) (q : Quick Γ n) (a : Quick Γ x) :
    Quick Γ (fun i => value (D i) (n i) (x i)) :=
  fast_combine q (d.first.get a) (d.second.get a)

theorem fast_range (d : Quick Γ (fun i => both (l i) (A i) (n i)))
    (w : ∀ i, ordered (A i)) (q : Quick Γ n) (a : Quick Γ x) :
    Quick Γ (fun i => rangeRows (l i) (A i) (n i) (x i)) :=
  (fast_value d q a).congr (by intro i; rw [value_eq _ (w i)])

end Reach.Sweeps
