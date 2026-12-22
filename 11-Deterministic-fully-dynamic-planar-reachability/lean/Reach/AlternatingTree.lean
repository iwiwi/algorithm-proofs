module
public import Reach.RootedChoices

@[expose] public section

/-! Build a spanning tree directed consistently within each level. -/
namespace Reach.Paths
open Wagner _root_.Reach.Sep Flux Tape
variable {V X E : Type} {G T : Rel V} {r : V} {d : V → Nat} {x y z : X}

variable {u v w : V}

def ordered (G : Rel V) (r u v : V) :=
  better G r u v ∧ direction G (level G r v) u v

theorem turn_parent {i j} (q : Turn G r i j v) (n : v ≠ r)
    (a : level G r v = i) (b : steps G r v = j) : ∃ u, ordered G r u v := by
  cases q with
  | start => exact (n rfl).elim
  | bump q =>
    have := at_most q
    omega
  | @step i j u v q e =>
    refine ⟨u,?_,by rw [a]; exact e⟩
    have k := at_most q
    unfold better
    by_cases t : level G r u = i
    · have l : steps G r u ≤ j := by
        unfold steps
        rw [t]
        exact least_le q
      omega
    omega

theorem ordered.plainEdge (h : ordered G r u v) : plain G u v := by
  have j := h.2
  refine ⟨h.1.ne,?_⟩
  unfold direction at j
  split at j
  · exact .inl j
  exact .inr j

theorem alternating_tree [Listed V] (h : linked (plain G)) (a : endAt (plain G) r) :
    ∃ T, Span (plain G) T r (depth G r) ∧ ∀ u v, T u v → ordered G r u v := by
  apply construct_span _ a (start_depth G r)
  intro v b c
  obtain ⟨u,m⟩ := turn_parent (optimum (h _ _ a b)) c rfl rfl
  exact ⟨u,m.plainEdge,m.1.strict,m⟩

def aligned (G T : Rel V) (r : V) := ∀ u v, T u v → ordered G r u v

theorem level_rises (h : aligned G T r) (t : Path T u v) : level G r u ≤ level G r v := by
  induction t with
  | nil => exact Nat.le_refl _
  | step _ e ih =>
    have k := (h _ _ e).1
    unfold better at k; omega

theorem uniform_run (h : aligned G T r) (t : Path T u v) (e : level G r u = level G r v) :
    Path (direction G (level G r u)) u v := by
  induction t with
  | nil => exact .nil
  | step q b ih =>
    have l := level_rises h q
    have k := level_rises h (.edge b)
    exact (ih (by omega)).step (by rw [e]; exact (h _ _ b).2)

def linear (G : Rel V) (P : PredV V) :=
  ∀ u v, P u → P v → Path G u v ∨ Path G v u

theorem ancestors {S} (h : Arbo.Tree T r S d) (p : Path T u w) (q : Path T v w) :
    Path T u v ∨ Path T v u := by
  induction p with
  | nil => exact .inr q
  | @step x y z b ih =>
    cases q with
    | nil => exact .inl (z.step b)
    | step q e =>
      have t := h.unique _ _ _ b e
      subst x
      exact ih q

theorem comparable (h : aligned G T r) (p : Path T u v) (e : level G r u = level G r v) :
    Path G u v ∨ Path G v u := by
  have k := uniform_run h p e
  by_cases t : level G r u % 2 = 0
  · exact .inl (k.expand fun _ _ b => .edge (by simpa only [direction,ite_eq_left t] using b))
  right
  clear p e
  induction k with
  | nil => exact .nil
  | step _ b ih =>
    simp only [direction,ite_eq_right t] at b
    exact (Path.edge b).trans ih

theorem path_linear (h : aligned G T r) (s : Span (plain G) T r d) (w : V) (i : Nat) :
    linear G (fun v => Path T v w ∧ level G r v = i) := by
  rintro u v ⟨a,c⟩ ⟨b,f⟩
  rcases ancestors s.tree a b with k|k
  · exact comparable h k (c.trans f.symm)
  exact (comparable h k (f.trans c.symm)).symm

end Reach.Paths
