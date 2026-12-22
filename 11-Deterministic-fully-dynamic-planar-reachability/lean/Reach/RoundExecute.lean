module
public import Reach.RoundCompute

@[expose] public section

/-! The matching and parent dictionaries cost soft-linear work in the sheet length. Numeric identifiers are copied from the previous round. -/
namespace Reach.Bracket
open Flux Tape Thirds Pairs Alg
variable {V E : Type} {p : Ends V E} {r : Dart E → Dart E} {u : E → Nat} {v : V → Nat}
  {j : Dart E → Nat} {S : Foil.Sheet} {T : Foil.Tags} {L : List E} {U : List V}
  {B C : V → VertexTree V} {N M : Tree Nat} {x y z : V} {e b : E} {m : PredV E} {k i n : Nat}
open Word
variable {I J : Type} {Γ : Env I} {Δ : Env J} {π : J → I}
  {S : I → Foil.Sheet} {T : I → Foil.Tags} {G : I → Cotree.Items}
  {a : I → Foil.Row} {N M : I → Tree Nat} {A : I → Wave.Arcs}
  {i l : I → Nat} {b : I → DF.Call}

theorem copies_offer : Copies offer := by
  intro B h M a s t
  have m : valid B (put (Nat.min a.1 a.2)) := Nat.lt_of_le_of_lt (Nat.min_le_left ..) t.1
  unfold offer
  split
  · exact s
  exact Tree.valid_set (v:=some (Nat.min a.1 a.2)) h
    (Tree.valid_set (v:=some (Nat.min a.1 a.2)) h s ⟨h,m⟩ _) ⟨h,m⟩ _

theorem fast_offer (q : Quick Γ M) (z : Quick Γ b) :
    Quick Γ (fun i => offer (M i) (b i)) :=
  let w := (z.first.min z.second).some
  ((q.get z.first).isSome.orElse (q.get z.second).isSome).ifTrue q
    ((q.set z.first w).set z.second w)

theorem make_greedy (l : Quick Γ A) :
    Makes Γ (fun i => greedy (A i)) (fun i => (A i).length) :=
  l.foldCopy (leaf _) copies_offer (fun _ _ _ t z => fast_offer t z)

theorem make_parents (g : Quick Γ G) (h : bounded Γ.size (fun i => (G i).length)) :
    Makes Γ (fun i => parents (G i)) (fun i => (G i).length) := by
  apply (make_jobs g h).join
  intro J Δ π p z
  exact (make_greedy z).relax (by
    intro j; rw [jobs,Cotree.erase,List.length_map]; exact List.length_filter_le ..)

theorem make_remap (s : Quick Γ S) (q : Quick Γ N) (t : Quick Γ M) :
    Makes Γ (fun i => remap (S i) (N i) (M i)) (fun i => (S i).length) := by
  apply (s.map (m:=fun i => assign (N i) (M i)) (by
    intro J Δ π x p _ z
    have a := z.second.second.second.first
    exact a.pair (look (p.get t) (look (p.get q) a)))).join
  intro J Δ π p z
  exact z.table.relax (by intro i; simp)

theorem arcs_le (s : Foil.Sheet) (t : Foil.Tags) (q : Tree Nat) :
    (arcs s t q).length ≤ s.length := by
  rw [arcs,List.length_map]; exact List.length_filter_le ..

theorem make_tick (s : Quick Γ S) (t : Quick Γ T) (q : Quick Γ N)
    (h : bounded Γ.size (fun i => (S i).length)) :
    Makes Γ (fun i => tick (S i) (T i) (N i)) (fun i => (S i).length) := by
  apply (make_arcs s t q).join
  intro J Δ π p g
  apply ((make_parents g (p.small (h.le fun _ => arcs_le ..))).relax
    (b:=fun j => (S (π j)).length) (fun _ => arcs_le ..)).join
  intro K Ω ρ y a
  have d := p.compose y
  exact make_remap (d.get s) (d.get q) a

end Reach.Bracket
