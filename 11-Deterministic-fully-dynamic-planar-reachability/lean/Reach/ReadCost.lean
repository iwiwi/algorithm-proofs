module
public import Reach.TreeStamp

@[expose] public section

/-! Uniform creation of the face and edge lists. Costs count every occurrence and every label lookup. -/
namespace Reach.Foil
open Flux Tape Alg RingCode
variable {V E F : Type} {p : Ends V E} {d : Ends F E} {r : Dart E → Dart E}
  {L : List E} {U : List V} {W : List F} {u : E → Nat} {v : V → Nat} {f : F → Nat}
  {j : Dart E → Nat} {x y : Dart E} {R : Nat}
variable {I J : Type} {Γ : Env I} {Δ : Env J} {π : J → I}
  {S : I → Sheet} {a : I → Row} {r : I → Nat} {T : I → Tags}
  {G : I → Cotree.Items} {D : I → Tree Nat} {t : I → Cotree.Pick}

theorem make_numbers (q : Quick Γ S) :
    Makes Γ (fun i => numbers (S i)) (fun i => (S i).length) :=
  q.map (m:=fun _ => Prod.fst) (fun _ _ _ _ _ l => l.first)

theorem make_turns (q : Quick Γ S) :
    Makes Γ (fun i => turns (S i)) (fun i => (S i).length) :=
  q.map (m:=fun _ a => (mate a,rotation a)) (fun _ _ _ _ _ l =>
    l.second.first.pair l.second.second.first)

theorem make_labels (q : Quick Γ S) :
    Makes Γ (fun i => labels (S i)) (fun i => (S i).length) := by
  apply (make_numbers q).join
  intro J Δ π p z
  apply (p.lift (make_turns q)).join
  intro K Ω ρ k u
  apply (make_trace u (k.get z)).slow
  exact (Soft.point (by intro i; simp [turns])).plus (Soft.point (by intro i; simp [numbers]))

theorem make_dual (q : Quick Γ D) (m : Quick Γ a) :
    Quick Γ (fun i => dual (D i) (a i)) :=
  (q.lookup m.first (constant _ 0)).pair
    ((q.lookup m.second.first (constant _ 0)).pair m.second.second.second.second.second)

theorem make_graph (q : Quick Γ S) :
    Makes Γ (fun i => graph (S i)) (fun i => (S i).length) := by
  apply (make_labels q).join
  intro J Δ π p h
  exact (p.get q).map (m:=fun i => dual (labels (S (π i)))) (fun _ _ _ k _ l =>
    make_dual (k.get h) l)

theorem make_faces (g : Quick Γ G) :
    Makes Γ (fun i => faces (G i)) (fun i => (G i).length) := by
  apply (g.map (m:=fun _ => Prod.fst) (fun _ _ _ _ _ l => l.first)).join
  intro J Δ π p k
  exact (fast_unique k).relax (fun i => by simp)

theorem face_length (G : Cotree.Items) : (faces G).length ≤ G.length := by
  simpa [faces] using unique_le (G.map Prod.fst)

theorem make_mark (g : Quick Γ G) (l : Quick Γ r)
    (z : bounded Γ.size (fun i => (G i).length)) :
    Makes Γ (fun i => mark (G i) (r i)) (fun i => (G i).length) := by
  apply (make_faces g).join
  intro J Δ π p h
  exact (Cotree.run_charged (p.get g) h (h.headD (constant _ 0)) (p.get l)
    (p.small (z.add (z.le (fun i => face_length _))))).slow
      ((Soft.point (fun _ => Nat.le_succ _)).plus (Soft.point fun _ => Nat.le.step (face_length _)))

end Reach.Foil
