module
public import Reach.MatchingStars

@[expose] public section

/-! Bound the two directions of support change separately by the
number of marked ports. Group identities can be preserved on all
components with unchanged representations. -/
namespace Reach.Pairs
open Thirds Tape Flux Patch Cost Ports
variable {V E : Type} [DecidableEq V] {p : Ends V E} {U : List V}
  {N : V → Nat} {S : PredV E} {s z z' : Live E} {A B C : V → VertexTree V}
  {next : Live E → Operation E → Live E} {inv : Live E → Prop}
  {step : Live E → (V → VertexTree V) → Operation E → V → VertexTree V}
  {n i j k b : Nat} {D : PredV Nat} {bank old : Cache} {scope : Signal Nat}
  {c : Component n} {ι : c.ports → V} {η : c.f.Edge → E}
variable {g h : Group n V E} {G H : List (Group n V E)}
    {o a u : Cache} {pay time work : Nat}
open Naming

theorem gone (d : Family p N G) (u : Inject N) (marks : Budget D k)
    (shared : ∀ g, g ∈ G → ∀ x : Dart g.c.f.Edge,
      ¬D (g.c.a (site g.c.f.ends x)) → g.key x.1 ∈ labelsOf H) :
    Budget (fun e => e ∈ labelsOf G ∧ e ∉ labelsOf H) (3*k) := by
  obtain ⟨L,_,c,w⟩ := d.small
  have b : Budget (centers D ∘ N) k := Patch.pull u (center_budget marks) (fun _ t => t)
  apply (neighborhood b _ (near_budget c)).sub (by omega)
  rintro e ⟨m,r⟩
  have t := w _ m
  obtain ⟨g,z,y⟩ := List.mem_flatMap.mp m
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp y
  let x : Dart g.c.f.Edge := (i,false)
  let a := site g.c.f.ends x
  have marked : D (g.c.a a) := Classical.byContradiction (fun q => r (shared _ z x q))
  have s := d.labels _ z
  refine ⟨g.port a,?_,t,?_⟩
  · rw [Function.comp_apply,s.2.2.2,center]
    exact marked
  rw [meets,s.2.2.1,relabel,Component.support,byName,rev]
  split
  · exact .inr rfl
  exact .inl rfl

theorem OrderedEdit.count (z : OrderedEdit G H D) (l : Family p N G) (r : Family p N H)
    (ij : Inject p) (u : Inject N) (marks : Budget D k) :
    Budget (fun e => e ∈ labelsOf G ∧ e ∉ labelsOf H) (3*k) ∧
    Budget (fun e => e ∈ labelsOf H ∧ e ∉ labelsOf G) (3*k) :=
  ⟨gone l u marks (fun _ i => cross_old l r z ij u i),
   gone r u marks (fun _ i => cross_new l r z ij u i)⟩

def affected (G H : List (Group n V E)) (D : PredV Nat) :=
  ∀ g, g ∈ H → g ∉ G → ∃ x, D (g.c.a x)

omit [DecidableEq V] in
theorem introduced_count (d : clean H) (t : affected G H D) (m : Budget D k) :
    introducedAll G H ≤ k := by
  classical
  obtain ⟨L,l,u⟩ := center_budget m
  have recBound (A : List (Group n V E)) (q : clean A) (v : affected G A D) :
      introducedAll G A ≤ count (zone A) L := by
    induction A with
    | nil => exact Nat.zero_le _
    | cons g A ih =>
      rw [introducedAll,List.map_cons,List.sum_cons,zone,split_count q.1]
      apply Nat.add_le_add _ (ih q.2 (fun h r => v _ (.tail _ r)))
      rw [introduced]
      split
      · exact Nat.zero_le _
      rename_i b
      obtain ⟨x,j⟩ := v g (.head _) b
      have y := u _ ((center _ _).mpr j)
      exact List.length_pos_of_mem (List.mem_filter.mpr ⟨y,tag_on.mpr ⟨x,rfl,rfl⟩⟩)
  exact Nat.le_trans (recBound H d t) (Nat.le_trans (List.length_filter_le _ _) l)

end Reach.Pairs
