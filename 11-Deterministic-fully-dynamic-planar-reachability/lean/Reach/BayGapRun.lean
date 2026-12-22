module
public import Reach.BayGaps

@[expose] public section

/-! RAM cost of reading the dart names, projecting to stamps, reversing and accumulating runs. -/
namespace Reach.Bay
open Flux Tape Alg
variable {E F : Type} {p : Ends Nat E} {d : Ends F E} {r : Dart E → Dart E}
  {a : Signal Nat} {k : Signal E} {u : E → Nat} {j : Dart E → Nat}
  {L : List E} {W : List F} {i : F → F} {x y z : Dart E} {w : List (Dart E)}
  {t : F} {b : Bool} {n m g : Nat}
open Word
variable {I J K : Type} {Γ : Env I} {Δ : Env J} {Ω : Env K} {π : J → I}
  {S : I → Sheet} {D : I → Lookup} {P : I → Pair} {t : I → Row}
  {A B : I → Wave.Arcs} {v w : I → List Nat} {n m x y : I → Nat}

variable {T : I → Bits} {B : I → Stream} {L : I → List (Option Bool)} {r : I → Option Bool}

theorem stream_ok {b : Nat} (l : 1 < b) (z : Stream) : valid b (put z) :=
  ⟨bit_ok l _,(valid_list l).mpr (fun _ _ => bit_ok l _)⟩

theorem fast_tick (a : Quick Γ r) (h : Quick Γ B) :
    Quick Γ (fun i => tick (r i) (B i)) :=
  (a.isSome.ifTrue ((Sweeps.xor_fast (a.getD (flag _ false)) h.first).pair h.second)
    ((flag _ false).pair (h.first.cons h.second))).congr (by intro i; cases r i <;> rfl)

theorem run_ticks (w : Quick Γ L) :
    Makes Γ (fun i => ((L i).foldr tick (false,[])).2) (fun i => (L i).length) := by
  apply w.reverse.join
  intro J Δ π p q
  have z := q.foldCopy (F:=fun y x => tick x y) ((flag _ false).pair (empty _ (X:=Bool)))
    (fun _ l _ _ _ _ => stream_ok l _) (fun _ _ _ h x => fast_tick x h)
  apply (z.relax (b:=fun j => (L (π j)).length) (by intro; simp)).join
  intro K Ω ρ u r
  apply (r.second.cost _).congr
  intro i
  simp [List.foldl_reverse]

theorem make_gaps_aux (d : Quick Γ D) (t : Quick Γ T) (q : Quick Γ v) :
    Makes Γ (fun i => (run (D i) (T i) (v i) (false,[])).2) (fun i => (v i).length) := by
  apply (q.map (m:=fun i => stamp (D i) (T i)) ?_).join
  · intro J Δ π p r
    exact (run_ticks r).relax (by intro; simp)
  intro J Δ π x p _ a
  have z := fast_get (p.get d) a
  exact (fast_keep z).only (fast_value (p.get t) z.second.second.second.second.second.first)

theorem make_gaps (s : Quick Γ S) (t : Quick Γ (fun i => raw (S i))) (e : ∀ i, Works (S i))
    (b : Bool) :
    Makes Γ (fun i => gaps (S i) b) (fun i => (S i).length) := by
  apply ((make_dir s).pair (make_rings s e)).join
  intro J Δ π p a
  have z : Quick Δ (fun j => take (rings (S (π j))) b) := by
    cases b; exact a.second.first; exact a.second.second
  exact (make_gaps_aux a.first (p.get t) z).relax (fun _ => (e _).bound b)

theorem short_ticks (L : List (Option Bool)) : (L.foldr tick (false,[])).2.length ≤ L.length := by
  induction L with
  | nil => exact Nat.le_refl _
  | cons a L ih => cases a <;> simp only [List.foldr_cons,tick,List.length_cons] <;> omega

theorem short_gaps {S : Sheet} (e : Works S) (b : Bool) : (gaps S b).length ≤ S.length := by
  apply Nat.le_trans (short_ticks _)
  rw [List.length_map]
  exact e.bound b

end Reach.Bay
