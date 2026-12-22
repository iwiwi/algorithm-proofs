module
public import Reach.PivotScan

@[expose] public section

/-! All four candidate scans and the final branch among the two diagonal and the two adjacent pairs. -/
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

theorem fast_one (h : Quick Γ d) : Quick Γ (fun i => one (d i)) :=
  let p := hit_read h
  make_choice p.second.first p.second.second p.first.some (missing _)

theorem fast_rowOf (t : Quick Γ q) : Quick Γ (fun i => rowOf (q i)) := by
  apply t.optionCases
  · intro J Δ π u e
    exact (missing _).congr (by intro j; rw [e]; rfl)
  intro J Δ π x u e h
  exact (hit_read h).first.some.congr (by intro j; rw [e]; rfl)

theorem fast_cut (t : Quick Γ q) (v : Quick Γ b) :
    Quick Γ (fun i => cut (q i) (b i)) := by
  apply t.optionCases
  · intro J Δ π u e
    exact (u.get v).congr (by intro j; rw [e]; rfl)
  intro J Δ π x u e h
  exact (hit_read h).second.first.congr (by intro j; rw [e]; rfl)

theorem fast_two (v : Quick Γ b) (t : Quick Γ r) (h : Quick Γ q) :
    Quick Γ (fun i => two (b i) (r i) (q i)) :=
  make_choice (fast_cut t v) (fast_cut h ((constant _ 3).mul v)) (fast_rowOf t) (fast_rowOf h)

def override (x : Option Hit) (y : Choice) := match x with
  | none => y
  | some w => one w

theorem fast_override (t : Quick Γ r) (w : Quick Γ o) :
    Quick Γ (fun i => override (r i) (o i)) := by
  apply t.optionCases
  · intro J Δ π u e
    exact (u.get w).congr (by intro j; rw [e]; rfl)
  intro J Δ π x u e h
  exact (fast_one h).congr (by intro j; rw [e]; rfl)

theorem make_select {H L : I → Column} (h : Quick Γ n)
    (f : Access Γ F) (g : Access Γ G) (u : Access Γ H) (v : Access Γ L) :
    Makes Γ (fun i => select (n i) (F i) (G i) (H i) (L i)) n := by
  apply h.range.join
  intro J Δ π p k
  have work {D Q : I → Column} (d : Access Γ D) (q : Access Γ Q) :=
    (make_candidates (F:=fun j => D (π j)) (G:=fun j => Q (π j))
      (d.get p) (q.get p) k).relax (b:=fun j => n (π j)) (by intro j; simp)
  apply (((work f u).pair (work g v)).pair ((work f g).pair (work u v))).join
  intro K Ω ρ t z
  have a := fast_two ((t.get (p.get h)).div (constant _ 4)) z.second.first z.second.second
  exact ((fast_override z.first.first (fast_override z.first.second a)).congr
    (by intro j; simp only [override,select]; grind)).cost _

end Reach.Sweeps
