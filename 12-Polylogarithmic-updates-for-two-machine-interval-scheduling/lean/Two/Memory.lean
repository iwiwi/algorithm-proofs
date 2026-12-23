module
public import Two.Descent

@[expose] public section
namespace Two.RAM

open Machine

/-- Entries store the exact key for their path. A missing entry encodes nil. -/
structure CleanTree (t : Trie Value) : Prop where
  ready : t.Ready
  valid : ∀ p e, t.find p = some e → p = key e.index ∧ e.path = p ∧ e.value ≠ .nil

/-- Relating a finite value to the extensional specification. -/
inductive Represents : Value → Cell → Prop where
  | nil : Represents .nil .nil
  | num (i : Int) : Represents (.num i) (.num i)
  | sym (i : Nat) : Represents (.sym i) (.sym i)
  | pair : Represents a x → Represents b y → Represents (.pair a b) (.pair x y)
  | dict : CleanTree t → (∀ i, Represents (get t i).1 (d i)) →
      Represents (.dict t) (.dict d)

variable {a b : Value} {x y : Cell} {k : Int} {t : Trie Value} {d : Int → Cell}

theorem Represents.isNil (r : Represents a x) : a = .nil ↔ x = .nil := by
  cases r <;> simp

theorem Represents.isNum {i : Int} (r : Represents a (.num i)) :
    a = .num i := by cases r; rfl

theorem Represents.split (r : Represents a (.pair x y)) :
    ∃ u v, a = .pair u v ∧ Represents u x ∧ Represents v y := by
  cases r with
  | pair f g => exact ⟨_,_,rfl,f,g⟩

theorem Represents.empty : Represents (.dict .vacant) (.dict (fun _ => .nil)) := by
  refine .dict ⟨.empty,by simp⟩ ?_
  intro i
  have e : (Trie.read (.vacant : Trie Value) (key i)).1 = none := Trie.vacant_find _
  simp only [get,e]; exact .nil

theorem get_bound (t : Trie Value) (k : Int) : (get t k).2 ≤ 16*bits k := by
  simp only [get,Trie.read_cost]
  have := key_length k
  have : 2 ≤ bits k := Nat.le_add_right ..
  omega

theorem set_bound (t : Trie Value) (k : Int) (a : Value) :
    (set t k a).2 ≤ 16*bits k := by
  simp only [set,Trie.write_cost]
  have := key_length k
  have : 2 ≤ bits k := Nat.le_add_right ..
  omega

theorem seek_bound (rev : Bool) (t : Trie Value) (l r : Int) :
    (seek rev t l r).2 ≤ 16*(bits l + bits r) := by
  have kl := key_length l
  have kr := key_length r
  have : 2 ≤ bits l := Nat.le_add_right ..
  cases rev <;> simp only [seek, Bool.false_eq_true, ite_true, ite_false,
      Trie.next_cost] <;> split
  · omega
  · rename_i e eq
    have := Trie.ordered_cost false e.path (key r)
    omega
  · omega
  · rename_i e eq
    have := Trie.ordered_cost true e.path (key l)
    omega

def fresh (k : Int) (a : Value) : Option (Entry Value) :=
  match a with | .nil => none | _ => some (Entry.mk k (key k) a)

theorem CleanTree.write (h : CleanTree t) (k : Int) (a : Value) :
    CleanTree (t.plant (fresh k a) (key k)) := by
  apply CleanTree.mk (h.ready.plant ..)
  intro p e r
  rcases Trie.origin r with u|⟨rfl,x⟩
  · exact h.valid _ _ u
  · cases a <;> simp [fresh] at x <;> subst e <;> simp

def payload : Option (Entry Value) → Value
  | none => .nil
  | some e => e.value

theorem get_val (t : Trie Value) (i : Int) :
    (get t i).1 = payload (t.find (key i)) := by
  simp only [get,Trie.find]
  cases (t.read (key i)).1 <;> rfl

theorem Represents.change (h : Represents (.dict t) (.dict d)) (k : Int)
    (v : Represents a x) : Represents (set t k a).1 (.dict (put d k x)) := by
  cases h with
  | dict ht f =>
    rw [show (set t k a).1 = .dict (t.plant (fresh k a) (key k)) by cases a <;> rfl]
    refine .dict (ht.write k a) ?_
    intro i
    change Represents (get (t.plant (fresh k a) (key k)) i).1 _
    rw [get_val,Trie.change,put]
    by_cases e : i=k
    · subst i
      simp only [ite_true]
      have eq : payload (fresh k a) = a := by cases a <;> rfl
      rwa [eq]
    · rw [ite_eq_right e,ite_eq_right e,← get_val]; exact f _

theorem Represents.found (r : Represents (.dict t) (.dict d)) (i : Int) :
    d i ≠ .nil ↔ ∃ e, t.find (key i) = some e := by
  cases r with
  | dict g h =>
    have a := (h i).isNil
    rw [get_val] at a
    rw [Ne,← a]
    cases k : t.find (key i) with
    | none => simp [payload]
    | some e => simp [payload,(g.valid _ _ k).2.2]

end Two.RAM
