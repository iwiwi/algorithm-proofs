module
public import Reach.EdgeJournal

@[expose] public section

/-! Realize the journal fold by the finite word programs, including the two-key seen set and the physical output list. -/
namespace Reach.Process
open Word Alg Model Routine
variable {I J X Y : Type} {Γ : Env I} {n k i j a b : Nat} {A U : Arcs} {L R : List Cmd}

theorem small_row {T : Set2} (l : 1 < b) (h : valid b (Alg.put T)) (x : Nat) :
    valid b (Alg.put (row T x)) := by
  unfold row
  cases e : T.get x with
  | none => exact Tree.valid_tip l
  | some u => exact (valid_opt l).mp (Tree.valid_get h _) _ e

theorem small_write {T : Set2} (l : 1 < b) (h : valid b (Alg.put T)) (e : Nat × Nat) :
    valid b (Alg.put (write T e)) := by
  unfold write
  apply Tree.valid_set l h
  refine ⟨l,?_⟩
  exact Tree.valid_set (v:=some true) l (small_row l h _) ⟨l,l⟩ _

theorem copy_entry : Copies entry := by
  intro b h st u s k
  unfold entry
  split
  · exact s
  split
  · exact s
  split
  · exact ⟨small_write h s.1 _,h,k.2,s.2⟩
  exact ⟨small_write h s.1 _,s.2⟩

theorem fast_row {T : I → Set2} {u : I → Nat} (t : Quick Γ T) (v : Quick Γ u) :
    Quick Γ (fun i => row (T i) (u i)) := t.lookup v (leaf _)

theorem fast_present {T : I → Set2} {e : I → Nat × Nat} (t : Quick Γ T) (s : Quick Γ e) :
    Quick Γ (fun i => present (T i) (e i)) := ((fast_row t s.first).get s.second).isSome

theorem fast_write {T : I → Set2} {e : I → Nat × Nat} (t : Quick Γ T) (s : Quick Γ e) :
    Quick Γ (fun i => write (T i) (e i)) :=
  t.set s.first ((fast_row t s.first).set s.second (flag _ true).some).some

theorem fast_entry {s : I → Journal} {u : I → Cmd} (t : Quick Γ s) (v : Quick Γ u) :
    Quick Γ (fun i => entry (s i) (u i)) := by
  have add := (fast_write t.first v.second).pair
    ((v.first.eqNat (constant _ 1)).ifTrue (v.second.cons t.second) t.second)
  exact ((v.first.eqNat (constant _ 3)).ifTrue t ((fast_present t.first v.second).ifTrue t add)).congr
    (by intro i; simp [entry])

theorem fast_collect {L : I → List Cmd} (q : Quick Γ L) :
    Makes Γ (fun i => collect (L i)) (fun i => (L i).length) :=
  q.foldCopy ((leaf _).pair (empty _)) copy_entry (fun _ _ _ h j => fast_entry h j)

def replay (A : Arcs) (H : List Cmd) := (collect (H++initialArcs A)).2

theorem fast_replay {A : I → Arcs} {H : I → List Cmd} (q : Quick Γ A) (v : Quick Γ H) :
    Makes Γ (fun i => replay (A i) (H i)) (fun i => (H i).length+(A i).length) := by
  have init : Makes Γ (fun i => initialArcs (A i)) (fun i => (A i).length) :=
    q.map (m:=fun _ e => (1,e)) (fun _ _ _ _ _ z => (constant _ 1).pair z)
  apply (init.relax (b:=fun i => (H i).length+(A i).length) (fun _ => Nat.le_add_left ..)).join
  intro J Δ π p a
  apply ((p.get v).appendBound a (fun _ => Nat.le_add_right ..)).join
  intro K Ω ρ r l
  exact (fast_collect l).second.relax (by intro j; simp [initialArcs])

theorem replay_nodup (A : Arcs) (L : List Cmd) : (replay A L).Nodup := collect_nodup _

theorem replay_mem (A : Arcs) (L : List Cmd) (x y : Nat) :
    (x,y) ∈ replay A L ↔ target A L x y := collect_live ..

end Reach.Process
