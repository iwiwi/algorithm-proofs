module
public import Reach.BayNav

@[expose] public section

/-! Obtain a directed DFS route before following parent pointers in reverse. -/
namespace Reach.Chase
open Tape Alg Word
variable {X Y I J K : Type} {Γ : Env I} {Δ : Env J} {π : J → I}
  {f : Nat → Nat} {x y z i j k n : Nat} {L R : List Nat}

open DF

variable {A : DF.State} {G : Wave.Arcs} {r : Nat}

theorem visited (m : Path (Wave.arc G) r x) : has (visit G [r]) x := by
  induction m with
  | nil => exact seeded _ (.head _)
  | step _ a ih => exact ((inspected ..).neighbor ih a).1

theorem reaches_root (m : visit G [r] = A) {x : Nat} (t : has A x) :
    Path (child A) r x := by
  have q : DF.Forest A G := m ▸ inspected ..
  by_cases z : par A x = x
  · have eq := List.mem_singleton.mp (root_visited m (x:=x) ⟨t,z⟩)
    rw [eq]; exact .nil
  obtain ⟨u,_,_⟩ := q.up t z
  exact (reaches_root m u).step ⟨t,rfl,z⟩
termination_by pre A x
decreasing_by exact (q.up t z).2.1

def Nodes (G : Wave.Arcs) (L : List Nat) := ∀ x y, Wave.arc G x y → y ∈ L

theorem subset_nodes (h : DF.Forest A G) (p : Path (child A) x y) (k : Nodes G L) :
    follow (par A) y x ⊆ L := by
  suffices ∃ l, Until (par A) y x l ∧ l ⊆ L ∧ (x=y ∨ pre A x < pre A y) by
    obtain ⟨l,t,m,_⟩ := this
    rwa [follows t]
  induction p with
  | nil => exact ⟨[],⟨.stop _,rfl,by simp⟩,by simp,.inl rfl⟩
  | @step u v _ e ih =>
    obtain ⟨l,t,m,z⟩ := ih
    obtain ⟨_,s,a⟩ := h.parent_edge e
    have p : pre A x < pre A v := z.elim (fun f => f.symm ▸ s) (fun q => Nat.lt_trans q s)
    exact ⟨v::l,⟨.go (by rw [e.2.1]; exact t.walk),rfl,by
      intro b d
      rcases List.mem_cons.mp d with rfl|d
      · exact fun g => Nat.ne_of_lt p (congrArg (pre A) g.symm)
      exact t.openRun _ d⟩,List.cons_subset.mpr ⟨k _ _ a,m⟩,.inr p⟩

theorem chain (h : DF.Forest A G) (p : Path (child A) x y) :
    Until (par A) y x (follow (par A) y x) ∧ (follow (par A) y x).Nodup ∧
    (∀ z ∈ follow (par A) y x, pre A z ≤ pre A y) ∧
    (x=y ∨ pre A x < pre A y) := by
  induction p with
  | nil =>
    have d : Until (par A) x x [] := ⟨.stop _,rfl,by simp⟩
    rw [follows d]; exact ⟨d,.nil,by simp,.inl rfl⟩
  | @step u v _ e ih =>
    obtain ⟨t,m,s,z⟩ := ih
    have d := (h.parent_edge e).2.1
    have k : pre A x < pre A v := z.elim (fun f => f.symm ▸ d) (fun q => Nat.lt_trans q d)
    have r : Until (par A) v x (v::follow (par A) u x) := by
      refine ⟨.go (by rw [e.2.1]; exact t.walk),rfl,?_⟩
      intro b a
      rcases List.mem_cons.mp a with rfl|a
      · exact fun g => Nat.ne_of_lt k (congrArg (pre A) g.symm)
      exact t.openRun _ a
    rw [follows r]
    refine ⟨r,List.nodup_cons.mpr ⟨fun a => Nat.not_le_of_lt d (s _ a),m⟩,?_,.inr k⟩
    exact List.forall_mem_cons.mpr ⟨Nat.le_refl _,fun _ z => Nat.le_trans (s _ z) (Nat.le_of_lt d)⟩

theorem follow_step (h : DF.Forest A G) (p : Path (child A) x y) (e : child A y z) :
    follow (par A) z x = z::follow (par A) y x := by
  have t := (chain h p).1
  have n : z ≠ x := by
    intro g
    have d := (h.parent_edge e).2.1
    have w := (chain h p).2.2.2
    subst z
    grind
  exact follows ⟨.go (by rw [e.2.1]; exact t.walk),rfl,List.forall_mem_cons.mpr
    ⟨n,t.openRun⟩⟩

end Reach.Chase
