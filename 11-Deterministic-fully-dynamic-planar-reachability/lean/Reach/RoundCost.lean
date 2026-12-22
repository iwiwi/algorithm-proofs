module
public import Reach.RoundPlan

@[expose] public section

/-! Cost of evaluating a layer or tabulating every layer. Revisiting earlier levels adds only a logarithmic factor. -/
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

def levels (S : Foil.Sheet) (T : Foil.Tags) (h : Nat) :=
  table ((List.range (h+1)).map fun k => (k,layer S T k))

def fetch (D : Tree (Tree Nat)) (k : Nat) := (D.get k).getD .tip

theorem at_level (S : Foil.Sheet) (T : Foil.Tags) {k h : Nat} (a : k ≤ h) :
    fetch (levels S T h) k = layer S T k := by
  have z : (levels S T h).get k = some (layer S T k) := by
    apply table_unique
    intro t
    rw [List.mem_map]
    exact ⟨fun ⟨j,_,e⟩ => by cases e; rfl,fun e =>
      ⟨k,List.mem_range.mpr (by omega),Prod.ext rfl e⟩⟩
  rw [fetch,z,Option.getD_some]

theorem tiny_depth (z : bounded Γ.size i) :
    TinyCost Γ (fun j => depth (i j)) :=
  (tinyConst Γ 30).mul (TinyCost.sum (short_digits z) (tinyConst _ 1))

theorem quick_depth (g : Quick Γ i) :
    Quick Γ (fun j => depth (i j)) :=
  (constant _ 30).mul (Few.length ⟨g.digits,short_digits g.bound⟩).succ

theorem make_layer (s : Quick Γ S) (t : Quick Γ T)
    (z : bounded Γ.size (fun i => (S i).length)) (h : Quick Γ l) (u : TinyCost Γ l) :
    Makes Γ (fun i => layer (S i) (T i) (l i)) (fun i => (S i).length) := by
  apply Alg.rounds (val:=fun i => layer (S i) (T i)) h u _ (leaf _)
  · intro J Δ π k p _ _ a
    exact make_tick (p.get s) (p.get t) a (p.small z)
  obtain ⟨c,w⟩ := s.bound.common s.bound
  exact ⟨c,fun i => valid_layer _ (w i.val.1).1 (w i.val.1).2.1 _⟩

theorem make_levels (s : Quick Γ S) (t : Quick Γ T)
    (z : bounded Γ.size (fun i => (S i).length)) (h : Quick Γ l) (u : TinyCost Γ l) :
    Makes Γ (fun i => levels (S i) (T i) (l i)) (fun i => (S i).length) := by
  have q := (u.sum (tinyConst _ 1)).range h.succ
  have f := q.read.thread (op:=fun i k => (k,layer (S i) (T i) k))
    (w:=fun i _ => (S i).length) (by
      intro J Δ π x p m a
      have k : TinyCost Δ x :=
        TinyCost.ofLe (a:=fun j => l (π j)) (Soft.reindex p u) (fun j => Nat.le_of_lt_succ (List.mem_range.mp (m j)))
      exact (a.cost _).pair (make_layer (p.get s) (p.get t) (p.small z) a k))
  apply (f.slow ((q.count.times (fun i => (S i).length)).weaken
    (by intro i; simp only [tally_const,Nat.le_refl]))).join
  intro J Δ π p w
  exact (w.table.fast (TinyCost.ofLe (q.get p).count
    (fun i => by simp))).cost _

end Reach.Bracket
