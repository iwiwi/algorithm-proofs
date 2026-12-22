module
public import Reach.ReplayGraph

@[expose] public section

/-! The journal scanner keeps only the first write to each pair. Separate tries index the first and second components. -/
namespace Reach.Process
open Word Alg Model Routine
variable {I J X Y : Type} {Γ : Env I} {n k i j a b : Nat} {A U : Arcs} {L R : List Cmd}

abbrev Set2 := Tree (Tree Bool)
abbrev Journal := Set2 × Arcs
def row (T : Set2) (x : Nat) := (T.get x).getD .tip
def present (T : Set2) (e : Nat × Nat) := ((row T e.1).get e.2).isSome
def write (T : Set2) (e : Nat × Nat) := T.set e.1 (some ((row T e.1).set e.2 (some true)))

theorem present_write (T : Set2) (e f : Nat × Nat) :
    present (write T e) f = true ↔ e = f ∨ present T f = true := by
  unfold present write
  have eq : row (T.set e.1 (some ((row T e.1).set e.2 (some true)))) f.1 =
      if e.1 = f.1 then (row T e.1).set e.2 (some true) else row T f.1 := by
    rw [row,Tree.get_set]; split <;> rfl
  rw [eq]
  by_cases h : e.1 = f.1 <;> by_cases k : e.2 = f.2 <;> simp [h,k,Tree.get_set] <;> grind

theorem present_empty (e : Nat × Nat) : present .tip e = false := by
  simp [present,row,Tree.tip_get]

def entry (st : Journal) (u : Cmd) : Journal :=
  if u.1 = 3 then st else if present st.1 u.2 then st else
    (write st.1 u.2, if u.1 = 1 then u.2::st.2 else st.2)

def collect (L : List Cmd) := L.foldl entry (.tip,[])

theorem collect_snoc (L : List Cmd) (u : Cmd) : collect (L++[u]) = entry (collect L) u := by
  rw [collect,List.foldl_append]; rfl

theorem entry_seen (st : Journal) (u : Cmd) (e : Nat × Nat) :
    present (entry st u).1 e = true ↔ present st.1 e = true ∨ affects u e := by
  unfold entry affects
  split
  · simp_all
  split
  · rename_i _ h
    exact ⟨Or.inl,fun v => v.elim id (fun k => k.2 ▸ h)⟩
  simp only [present_write]; grind

theorem entry_out (st : Journal) (u : Cmd) (e : Nat × Nat) :
    e ∈ (entry st u).2 ↔ e ∈ st.2 ∨
      (present st.1 e = false ∧ affects u e ∧ u.1 = 1) := by
  unfold entry affects
  split
  · simp_all
  split
  · grind
  split <;> simp <;> grind

theorem seen_collect (L : List Cmd) (e : Nat × Nat) :
    present (collect L).1 e = true ↔ ∃ u ∈ L, affects u e := by
  induction L using Word.backInd with
  | nil => simp [collect,present_empty]
  | append_singleton p u ih => simp [collect_snoc,entry_seen,ih,or_and_right,exists_or]

theorem snoc_live (L : List Cmd) (u : Cmd) (e : Nat × Nat) :
    liveAt (L++[u]) e ↔ liveAt L e ∨ (present (collect L).1 e = false ∧ affects u e ∧ u.1 = 1) := by
  rw [←Bool.not_eq_true,seen_collect]
  induction L with
  | nil => simp [liveAt]
  | cons t p ih =>
    rw [List.cons_append,liveAt,liveAt,ih]
    simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left]
    split <;> grind

theorem collect_live (L : List Cmd) (e : Nat × Nat) :
    e ∈ (collect L).2 ↔ liveAt L e := by
  induction L using Word.backInd with
  | nil => exact iff_of_false (by simp [collect]) id
  | append_singleton p u ih => rw [collect_snoc,entry_out,ih,snoc_live]

theorem collect_marked (e : Nat × Nat) (h : e ∈ (collect L).2) : present (collect L).1 e = true := by
  rw [seen_collect]
  rw [collect_live] at h
  induction L with
  | nil => exact h.elim
  | cons u L ih =>
    rw [liveAt] at h
    split at h
    · exact ⟨u,by simp,by assumption⟩
    obtain ⟨v,k,a⟩ := ih h
    exact ⟨v,List.mem_cons_of_mem _ k,a⟩

theorem collect_nodup (L : List Cmd) : (collect L).2.Nodup := by
  induction L using Word.backInd with
  | nil => exact List.nodup_nil
  | append_singleton p u ih =>
    rw [collect_snoc,entry]
    split
    · exact ih
    split
    · exact ih
    rename_i _ h
    split
    · exact List.nodup_cons.mpr ⟨fun k => h (collect_marked _ k),ih⟩
    exact ih

end Reach.Process
