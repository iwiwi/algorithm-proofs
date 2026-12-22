module
public import Reach.RoundStep

@[expose] public section

/-! Compiling the quotient and degree passes. No upper bound on the multiplicity of dart rows is required. -/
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

theorem look (q : Quick Γ N) (h : Quick Γ i) :
    Quick Γ (fun i' => atId (N i') (i i')) := q.lookup h h

theorem make_push (q : Quick Γ N) (t : Quick Γ a) :
    Quick Γ (fun i => push (N i) (a i)) :=
  let w := t.second.second.second
  (look q w.first).pair ((look q w.second.first).pair w.second.second)

theorem make_current (h : Quick Γ T) (q : Quick Γ N) (t : Quick Γ a) :
    Quick Γ (fun i => current (T i) (N i) (a i)) :=
  let w := make_push q t
  (Foil.read_decision h w.second.second).first.both (w.first.eqNat w.second.first).neg

theorem make_arcs (s : Quick Γ S) (t : Quick Γ T) (q : Quick Γ N) :
    Makes Γ (fun i => arcs (S i) (T i) (N i)) (fun i => (S i).length) :=
  s.chooseMap (p:=fun i => current (T i) (N i)) (m:=fun i => push (N i))
    (fun _ _ _ h _ z => make_current (h.get t) (h.get q) z)
    (fun _ _ _ h _ z => make_push (h.get q) z)

theorem make_binders (g : Quick Γ G) :
    Makes Γ (fun i => binders (G i)) (fun i => (G i).length) :=
  g.map (m:=fun _ (a : Cotree.Item) => (a.1,a.2.2))
    (fun _ _ _ _ _ z => z.first.pair z.second.second)

theorem make_sizes (g : Quick Γ G) (h : bounded Γ.size (fun i => (G i).length)) :
    Makes Γ (fun i => sizes (G i)) (fun i => (G i).length) := by
  apply (make_binders g).join
  intro J Δ π p a
  apply (a.batch (op:=fun _ _ l => (uniques l).length) _).relax
  · intro i; simp [binders]
  intro K Ω ρ k t _ _ z
  apply (fast_unique z).join
  intro M Ξ σ u q
  apply (q.length _).relax
  · exact fun _ => unique_le _
  have e := ((p.compose t).compose u).small h
  apply e.le
  exact fun i => Nat.le_trans (unique_le _) (Nat.le_trans (bucket_length _) (by simp [binders]))

theorem make_jobs (g : Quick Γ G) (h : bounded Γ.size (fun i => (G i).length)) :
    Makes Γ (fun i => jobs (G i)) (fun i => (G i).length) := by
  apply (make_sizes g h).join
  intro J Δ π p a
  exact (p.get g).chooseMap (p:=fun j => allowed (sizes (G (π j))))
    (m:=fun _ (a : Cotree.Item) => (a.1,a.2.1))
    (fun _ _ _ t _ z => (((t.get a).lookup z.first (constant _ 0)).add
      ((t.get a).lookup z.second.first (constant _ 0))).le (constant _ 4))
    (fun _ _ _ _ _ z => z.first.pair z.second.first)

end Reach.Bracket
