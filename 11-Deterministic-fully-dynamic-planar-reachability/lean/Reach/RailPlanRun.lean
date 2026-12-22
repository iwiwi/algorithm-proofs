module
public import Reach.RailEmit

@[expose] public section

/-! Grouping and indexed signs for every child with one linear allowance for the parent. The bound also holds when the leaf branch computes and discards a reference. -/
namespace Reach.Rails
open Alg Flux Tape Thirds Bracket
variable {V E F X : Type} {p : Ends V E} {d : Ends F E} {r : Dart E → Dart E}
  {u : E → Nat} {v : V → Nat} {j : Dart E → Nat} {L H : List E} {U : List V} {W : List F}
  {N M : Tree Nat} {S : Foil.Sheet} {T : Foil.Tags} {a : Signal V} {x y z : V}
  {e : E} {w : Dart E} {i k n b : Nat}
open Word
variable {I J K : Type} {Γ : Env I} {Δ : Env J} {Ω : Env K} {π : J → I}
  {S C R : I → Foil.Sheet} {T : I → Foil.Tags} {t : I → Foil.Row} {b : I → Bool}
  {N M : I → Tree Nat} {x y i n k : I → Nat} {L : I → List Nat}

structure Sound (N M : Tree Nat) (R : Foil.Sheet) : Prop where
  current : Bay.Usable (slice N R)
  before : ∀ x ∈ down R M, Bay.Usable (sheet R.reverse M x)

theorem make_instructions (q : Quick Γ R) (m : Quick Γ M) (l : bounded Γ.size (fun i => (R i).length))
    (a : Quick Γ (fun i => Bay.gear (slice (N i) (R i)))) (u : ∀ i, Sound (N i) (M i) (R i)) :
    Makes Γ (fun i => instructions (N i) (M i) (R i)) (fun i => (R i).length) := by
  apply q.reverse.join
  intro J Δ π p t
  apply ((make_assign (p.get m) t).relax (b:=fun j => (R (π j)).length) (by intro; simp)).join
  intro K Ω ρ d r
  apply ((r.group.pair r.keys).relax (b:=fun j => (R (π (ρ j))).length)
    (by intro; simp [assign])).join
  intro V Ξ σ e g
  have w := p.compose (d.compose e)
  let τ i := π (ρ (σ i))
  let E i := assign (M (τ i)) (R (τ i)).reverse
  have z : Soft Ξ (fun i => tally (widths (E i)) (keys (E i))) (fun j => (R (τ j)).length) :=
    size_soft 2 (fun i => Nat.le_trans (widths_bill _) (by simp [E,assign]))
  apply (g.second.thread (op:=fun i x => (x,Bay.clamp (slice (N (τ i)) (R (τ i)))
    (sheet (R (τ i)).reverse (M (τ i)) x))) (w:=fun i => widths (E i)) ?_).slow z
  intro Y Θ μ x h b f
  have o := w.compose h
  apply (f.cost _).pair
  apply make_child (o.get m) ((h.get g.first).bucket f) _ (o.get a)
    (fun _ => (u _).current) (fun j => (u _).before _ (b j))
  exact (o.small l).le (fun j => Nat.le_trans (group_bound (R (τ (μ j))).reverse _ _)
    (Nat.le_of_eq List.length_reverse))

theorem make_plan (s : Quick Γ N) (m : Quick Γ M) (a : Quick Γ b) (q : Quick Γ R)
    (l : bounded Γ.size (fun i => (R i).length)) (u : ∀ i, Sound (N i) (M i) (R i)) :
    Makes Γ (fun i => plan (N i) (M i) (b i) (R i)) (fun i => (R i).length) := by
  apply (make_slice s q).join
  intro J Δ π p t
  have cost := slice_charge Δ (fun j => N (π j)) (fun j => R (π j))
  apply ((Bay.make_gear t (cost.bound (p.small l)) (fun _ => (u _).current)).slow cost).join
  intro K Ω ρ w z
  have d := p.compose w
  apply (z.first.cost _).pair
  apply (make_piece_cards (d.get s) (d.get m) (d.get a) (d.get q) z (fun _ => (u _).current)).pair
  apply (make_instructions (d.get q) (d.get m) (d.small l) z (fun _ => u _)).join
  intro V Ξ σ e g
  exact (((d.compose e).get a).ifTrue (Alg.empty _) g).cost _

end Reach.Rails
