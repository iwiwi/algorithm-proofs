module
public import Reach.UniqueNames

@[expose] public section

/-! A deterministic simultaneous search gives identical representatives on a strongly connected class. -/
namespace Reach.RingCode
open Flux Tape Alg
variable {X Y V E F : Type} {A B : List X} {s : X → X} {j : X → Nat}
  {x y : X} {u v i : Nat} {T : Tree Nat} {G : Wave.Arcs} {M : List Nat}

def trace (G : Wave.Arcs) (M : List Nat) : Tree Nat :=
  Wave.search G (M.map (fun x => (x,x)))

theorem earliest (G : Wave.Arcs) (M : List Nat) (u : Nat)
    (p : ∃ t ∈ M, Path (Wave.arc G) t u) :
    ∃ a b t, M = a ++ t::b ∧ (∀ k ∈ a, ¬Path (Wave.arc G) k u) ∧ Path (Wave.arc G) t u := by
  induction M with
  | nil => simp at p
  | cons x l ih =>
    by_cases h : Path (Wave.arc G) x u
    · exact ⟨[],l,x,rfl,by simp,h⟩
    obtain ⟨t,g,f⟩ := p
    have m : t ∈ l := (List.mem_cons.mp g).resolve_left fun z => h (z ▸ f)
    obtain ⟨a,b,k,rfl,d,w⟩ := ih ⟨t,m,f⟩
    exact ⟨x::a,b,k,rfl,fun i e => (List.mem_cons.mp e).elim (fun q => q.symm ▸ h) (d i),w⟩

theorem first (G : Wave.Arcs) (a b : List Nat) (t u : Nat)
    (d : ∀ k ∈ a, ¬Path (Wave.arc G) k u) (w : Path (Wave.arc G) t u) :
    (trace G (a++t::b)).get u = some t := by
  rw [trace,List.map_append,List.map_cons]
  apply Wave.first_source _ _ _ _ _ _ _ w
  rintro i j m
  obtain ⟨k,r,z⟩ := List.mem_map.mp m
  rw [←show k=i from congrArg Prod.fst z]
  exact d k r

theorem trace_member (g : u ∈ M) :
    DF.owner (trace G M) u ∈ M ∧ Path (Wave.arc G) (DF.owner (trace G M) u) u := by
  obtain ⟨a,b,t,rfl,d,w⟩ := earliest G M u ⟨u,g,.nil⟩
  rw [DF.owner,first G _ _ _ _ d w,Option.getD_some]
  exact ⟨by simp,w⟩

theorem trace_eq (g : u ∈ M) (a : Path (Wave.arc G) u v) (b : Path (Wave.arc G) v u) :
    DF.owner (trace G M) u = DF.owner (trace G M) v := by
  obtain ⟨l,r,t,rfl,d,w⟩ := earliest G M u ⟨u,g,.nil⟩
  have k i m (p : Path (Wave.arc G) i v) := d i m (p.trans b)
  rw [DF.owner,DF.owner,first G _ _ _ _ d w,first G _ _ _ _ k (w.trans a)]

theorem make_trace {I : Type} {Γ : Env I} {G : I → Wave.Arcs} {M : I → List Nat}
    (g : Quick Γ G) (m : Quick Γ M) :
    Makes Γ (fun i => trace (G i) (M i)) (fun i => (G i).length + (M i).length) := by
  apply ((m.map (m:=fun _ x => (x,x)) (fun _ _ _ _ _ z => z.pair z)).relax
    (b:=fun i => (G i).length + (M i).length) (fun _ => Nat.le_add_left ..)).join
  intro J Δ π p k
  exact ((p.get g).search k).relax (fun i => by simp)

end Reach.RingCode
