module
public import Reach.PollIndex

@[expose] public section

/-! Charged endpoints, new-arc generation, promotion list and search for all repair starts. -/
namespace Reach.Poll
open Alg Process
noncomputable section
variable {g : Source} {A U : Arcs} {L : List Cmd} {u : Cmd} {e : DF.Call}
  {x y z i k R a b h : Nat}
open Word
variable {I J K : Type} {Γ : Env I} {Δ : Env J} {Ω : Env K} {π : J → I}
  {G : I → Source} {n x y : I → Nat} {A : I → Arcs} {L : I → List Cmd}
  {u : I → Cmd} {e : I → DF.Call}

variable (d : Quick Γ (fun i => dictionary (G i)))
include d

theorem quick_port (q : Quick Γ x) : Quick Γ (fun i => port (G i) (x i)) :=
  q.code ((d.first.bucket q).headD (constant _ 0))

theorem quick_node (q : Quick Γ x) : Quick Γ (fun i => node (G i) (x i)) :=
  Rails.fast_center (quick_port d q)

theorem fast_two (t : Quick Γ u) : Few Γ (fun i => two (G i) (u i)) :=
  ⟨(quick_port d t.second.first).cons ((quick_port d t.second.second).cons (empty _)),tinyConst _ 2⟩

theorem fast_starts (t : Quick Γ u) : Few Γ (fun i => starts (G i) (u i)) := by
  apply (fast_two d t).append
  have k := Sweeps.fast_marks d.second.first _ _ _ (Link.same Γ) (fast_key t.second)
  refine ⟨k.ifTrue ((fast_address t.second).cons (empty _)) (empty _),?_⟩
  apply (tinyConst _ 1).ofLe
  intro i; unfold spare; split <;> simp

theorem make_pins (q : Quick Γ L) :
    Makes Γ (fun i => pins (G i) (L i)) (fun i => (L i).length) :=
  q.flatThin (op:=fun i => two (G i)) (fun _ _ _ p _ v => fast_two (p.get d) v)

theorem make_placed (q : Quick Γ L) :
    Makes Γ (fun i => placed (G i) (L i)) (fun i => (L i).length) := by
  apply (fast_collect q).second.join
  intro J Δ π p t
  apply (t.map (m:=fun j e => (node (G (π j)) e.1,node (G (π j)) e.2)) _).relax
  · exact fun _ => extra_length _
  intro K Ω ρ e w _ v
  have a := (p.compose w).get d
  exact (quick_node a v.first).pair (quick_node a v.second)

end
end Reach.Poll
