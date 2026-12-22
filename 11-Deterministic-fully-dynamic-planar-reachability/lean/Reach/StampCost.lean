module
public import Reach.ReadCost

@[expose] public section

/-! The charged primal classification routine receives numerical rotation rows and a positive stride. -/
namespace Reach.Foil
open Flux Tape Alg RingCode
variable {V E F : Type} {p : Ends V E} {d : Ends F E} {r : Dart E → Dart E}
  {L : List E} {U : List V} {W : List F} {u : E → Nat} {v : V → Nat} {f : F → Nat}
  {j : Dart E → Nat} {x y : Dart E} {R : Nat}
variable {I J : Type} {Γ : Env I} {Δ : Env J} {π : J → I}
  {S : I → Sheet} {a : I → Row} {r : I → Nat} {T : I → Tags}
  {G : I → Cotree.Items} {D : I → Tree Nat} {t : I → Cotree.Pick}

theorem make_collect (g : Quick Γ G) (l : Quick Γ t) :
    Makes Γ (fun i => collect (G i) (t i)) (fun i => (G i).length) := by
  apply (g.map (m:=fun i => store (t i)) (fun _ _ _ p _ a =>
    a.second.second.pair ((Cotree.fast_tree (p.get l) a).pair
      (Cotree.fast_marked (p.get l).first a)))).join
  intro J Δ π p z
  exact z.table.relax (by intro i; simp)

theorem make_tags (q : Quick Γ S) (l : Quick Γ r)
    (z : bounded Γ.size (fun i => (S i).length)) :
    Makes Γ (fun i => tags (S i) (r i)) (fun i => (S i).length) := by
  apply (make_graph q).join
  intro J Δ π p g
  apply ((make_mark g (p.get l) (by simpa [graph] using p.small z)).relax
    (b:=fun j => (S (π j)).length) (by intro i; simp [graph])).join
  intro K Ω ρ h t
  exact (make_collect (h.get g) t).relax (by intro i; simp [graph])

theorem read_decision (t : Quick Γ T) (l : Quick Γ r) :
    Quick Γ (fun i => decision (T i) (r i)) :=
  t.lookup l ((Alg.flag _ false).pair (Alg.flag _ false))

end Reach.Foil
