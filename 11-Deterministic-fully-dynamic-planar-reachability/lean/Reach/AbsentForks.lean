module
public import Reach.ShortBatch

@[expose] public section

/-! Singleton pool labels need no cache record. Each missing
internal node pays for itself and up to two missing leaves. -/
namespace Reach.Tape.Layout
open Flux
variable {a : Signal Nat} {c : Bool → Layout} {l k : Layout} {i : Bool}
    {bank : Cache} {n : Nat}

def internalNode : Layout → Prop
  | .leaf _ => False
  | .fork _ _ => True

open Classical in
noncomputable def misses (bank : Cache) : Layout → List Layout
  | .leaf _ => []
  | .fork a c => if cached bank (.fork a c) then [] else
      .fork a c :: (misses bank (c false) ++ misses bank (c true))

theorem missed (m : k ∈ misses bank l) :
    k.branchOf l ∧ k.internalNode ∧ ¬cached bank k := by
  classical
  induction l with
  | leaf => contradiction
  | fork a c ih =>
    rw [misses] at m
    split at m
    · contradiction
    rename_i u
    rcases List.mem_cons.mp m with rfl|t
    · exact ⟨top _,True.intro,u⟩
    rcases List.mem_append.mp t with v|v
    · exact ⟨step (ih false v).1,(ih false v).2⟩
    exact ⟨step (ih true v).1,(ih true v).2⟩

theorem Partition.distinct (p : l.Partition) (bank : Cache) : (misses bank l).Nodup := by
  classical
  induction l with
  | leaf => exact List.nodup_nil
  | fork a c ih =>
    rw [misses]
    split
    · exact List.nodup_nil
    refine List.nodup_cons.mpr ⟨?_, List.nodup_append.mpr
      ⟨ih false (p.2 false),ih true (p.2 true),?_⟩⟩
    · intro h
      rcases List.mem_append.mp h with m|m <;> exact p.strict (missed m).1 rfl
    rintro l u _ t rfl
    have f := (p.2 false).inherits (missed u).1
    have g := (p.2 true).inherits (missed t).1
    obtain ⟨x,h⟩ := f.1.present
    exact Bool.false_ne_true (p.1.apart _ _ _ (f.2 _ h) (g.2 _ h))

theorem free (p : Consistent bank) (h : cached bank l) : edits bank l = 0 := by
  classical
  have paid (k) (m : cached bank k) : newNode bank k = 0 :=
    ite_eq_left (show found bank k from ⟨_,m,rfl,rfl⟩)
  induction l with
  | leaf => exact paid _ h
  | fork a c ih =>
    rw [edits,paid _ h,ih false (p.children _ _ h _),ih true (p.children _ _ h _)]

theorem account (p : Consistent bank) (l : Layout) :
    edits bank l ≤ 3*(misses bank l).length+1 := by
  classical
  have tiny (k) : newNode bank k ≤ 1 := by rw [newNode]; split <;> decide
  induction l with
  | leaf => exact tiny _
  | fork a c ih =>
    by_cases h : cached bank (.fork a c)
    · rw [free p h]; exact Nat.zero_le _
    rw [misses,ite_eq_right h,List.length_cons,List.length_append,edits]
    have := ih false
    have := ih true
    have := tiny (.fork a c)
    omega

theorem bound_edits (p : Consistent bank) (q : l.Partition)
    (b : Budget (fun k => k ∈ misses bank l) n) : edits bank l ≤ 3*n+1 := by
  have := Pairs.by_list (q.distinct bank) b (fun _ h => h)
  have := account p l
  omega

end Reach.Tape.Layout
