module
public import Two.KeyOrder

@[expose] public section
namespace Two.RAM.Trie

open Machine

variable {α : Type} {p q : List Bool} {t : Trie α} {v : Option (Entry α)}
  {e : Entry α} {d : Bool}

def find (t : Trie α) (p : List Bool) := (t.read p).1
def plant (t : Trie α) (v : Option (Entry α)) (p : List Bool) := (t.write v p).1

/-- Every cached endpoint agrees with the two child pointers. -/
inductive Ready : Trie α → Prop where
  | empty : Ready .vacant
  | tip (e : Entry α) : Ready (.tip e)
  | join {l r} : Ready l → Ready r → Ready (join l r)

@[simp] theorem read_cost (t : Trie α) (p : List Bool) :
    (t.read p).2 = p.length + 1 := by
  induction p generalizing t <;> simp [read, *]

@[simp] theorem write_cost (t : Trie α) (v : Option (Entry α)) (p : List Bool) :
    (t.write v p).2 = p.length + 1 := by
  induction p generalizing t <;> simp [write, *]

@[simp] theorem next_cost (t : Trie α) (p : List Bool) (d : Bool) :
    (next d t p).2 = p.length + 1 := by
  induction p generalizing t <;> simp [next, *]

theorem ordered_cost (d : Bool) (p q : List Bool) :
    (ordered d p q).2 ≤ q.length + 1 := by
  induction q generalizing p with
  | nil => cases p <;> simp [ordered]
  | cons b q ih =>
    cases p with
    | nil => simp [ordered]
    | cons a p =>
      rw [ordered]
      split
      · simpa using ih p
      · simp

theorem Ready.child (r : Ready t) (d : Bool) : Ready (t.child d) := by
  cases r <;> cases d <;> simp [Trie.join,Trie.child,Ready.empty] <;> assumption

theorem Ready.plant (r : Ready t) (v : Option (Entry α)) (p : List Bool) :
    Ready (t.plant v p) := by
  induction p generalizing t with
  | nil =>
    cases v with
    | none => exact .empty
    | some e => exact .tip e
  | cons b p ih =>
    cases b with
    | false => exact .join (ih (r.child false)) (r.child true)
    | true => exact .join (r.child false) (ih (r.child true))

@[simp] theorem find_cons (b : Bool) (p : List Bool) (t : Trie α) :
    t.find (b::p) = (t.child b).find p := rfl

@[simp] theorem vacant_find (p : List Bool) : (Trie.vacant : Trie α).find p = none := by
  induction p with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem find_same (t : Trie α) (v : Option (Entry α)) (p : List Bool) :
    (t.plant v p).find p = v := by
  induction p generalizing t with
  | nil => cases v <;> rfl
  | cons b p ih => cases b <;> exact ih _

theorem find_other (t : Trie α) (v : Option (Entry α)) (h : Ahead d p q) (ne : p ≠ q) :
    (t.plant v p).find q = t.find q := by
  induction p generalizing t q with
  | nil => cases q <;> simp [Ahead,ordered] at h ne
  | cons a p ih =>
    cases q with
    | nil => simp [Ahead,ordered] at h
    | cons b q =>
      by_cases u : a=b
      · subst b
        rw [front] at h
        have n : p ≠ q := fun k => ne (by rw [k])
        cases a <;> exact ih _ h n
      · cases a <;> cases b <;> first | rfl | contradiction

theorem change (t : Trie α) (v : Option (Entry α)) (x y : Int) :
    (t.plant v (key x)).find (key y) = if y=x then v else t.find (key y) := by
  by_cases e : y=x
  · subst y; exact (find_same ..).trans (ite_eq_left rfl).symm
  rw [ite_eq_right e]
  have n : key x ≠ key y := by
    intro u
    have a := (ascending y y).mpr (Int.le_refl _)
    have b : Ahead false (key x) (key y) := by rw [u]; exact a
    have c : Ahead false (key y) (key x) := by rw [u]; exact a
    exact e (Int.le_antisymm ((ascending ..).mp c) ((ascending ..).mp b))
  rcases Int.le_total x y with h|h
  · exact find_other t v ((ascending ..).mpr h) n
  · exact find_other t v ((key_order true ..).mpr h) n

theorem origin (g : (t.plant v p).find q = some e) :
    t.find q = some e ∨ (q=p ∧ v=some e) := by
  induction p generalizing q t with
  | nil =>
    cases q with
    | nil => exact .inr ⟨rfl,(find_same ..).symm.trans g⟩
    | cons b q => cases v <;> simp [plant,write,child] at g
  | cons a p ih =>
    cases q with
    | nil => cases a <;> contradiction
    | cons b q =>
      by_cases i : a=b
      · subst b
        have u : ((t.child a).plant v p).find q = some e := by cases a <;> exact g
        rcases ih u with k|⟨k,r⟩
        · exact .inl k
        · exact .inr ⟨congrArg _ k,r⟩
      · left; cases a <;> cases b <;> first | exact g | contradiction

end Two.RAM.Trie
