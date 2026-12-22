module
public import Reach.ReplayCost

@[expose] public section

/-! Recover the exact duplicate-free typed input required by a reset. This includes vertices incident only to new arcs. -/
namespace Reach.Process
open Word Alg Model Routine
variable {I J X Y : Type} {Γ : Env I} {n k i j a b : Nat} {A U : Arcs} {L R : List Cmd}

theorem shorten {V W : Type} {f : V → W} {p : List W}
    (ok : ∀ w ∈ p, ∃ v, w = f v) : ∃ l : List V, p = l.map f := by
  induction p with
  | nil => exact ⟨[],rfl⟩
  | cons x p ih =>
    obtain ⟨v,e⟩ := ok _ (List.mem_cons_self ..)
    obtain ⟨l,h⟩ := ih (fun w m => ok _ (List.mem_cons_of_mem _ m))
    exact ⟨v::l,by rw [List.map_cons,←h,e]⟩

theorem distinct_of_map {V W : Type} {p : List V} (f : V → W) (h : (p.map f).Nodup) :
    p.Nodup := by
  induction p with
  | nil => exact List.nodup_nil
  | cons x p ih =>
    rw [List.map_cons,List.nodup_cons] at h
    exact List.nodup_cons.mpr ⟨fun k => h.1 (List.mem_map_of_mem k),ih h.2⟩

theorem replay_typed (B : List (Fin n × Fin n)) (H : List (Op n)) :
    ∃ A : List (Fin n × Fin n), replay (Word.raw B) (H.map showOp) = Word.raw A ∧
      A.Nodup ∧ inputGraph A = applied B H := by
  have p : ∀ e ∈ replay (Word.raw B) (H.map showOp),
      ∃ v : Fin n × Fin n, e = (v.1.val,v.2.val) := by
    rintro ⟨x,y⟩ h
    obtain ⟨u,v,a,b,_⟩ := (true_at ..).mp ((replay_mem ..).mp h)
    exact ⟨(u,v),Prod.ext a b⟩
  obtain ⟨A,a⟩ := shorten (f:=fun v : Fin n × Fin n => (v.1.val,v.2.val)) p
  have k := replay_nodup (Word.raw B) (H.map showOp)
  rw [a] at k
  refine ⟨A,a,distinct_of_map _ k,?_⟩
  funext u v
  apply propext
  rw [←target_spec,←replay_mem,a]
  change inputGraph A u v ↔ (u.val,v.val) ∈ Word.raw A
  rw [←start_live]
  exact (target_spec A [] u v).symm

theorem replay_walk (B : List (Fin n × Fin n)) (H : List (Op n)) (s t : Fin n) :
    Wave.reach (replay (Word.raw B) (H.map showOp)) s.val t.val = true ↔
      Path (applied B H) s t := by
  have e : Wave.arc (replay (Word.raw B) (H.map showOp)) =
      target (Word.raw B) (H.map showOp) := by
    funext u v; exact propext (replay_mem ..)
  rw [Wave.reach_spec,e,walk_target]

end Reach.Process
