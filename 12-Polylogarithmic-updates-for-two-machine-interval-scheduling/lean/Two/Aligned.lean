module
public import Two.PathCopy

@[expose] public section

namespace Two.RAM
variable {α β : Type}

/-! Relate two tries built in step. The path, key, tree shape and cached
extrema are the same. Only the stored values need a relation. -/
inductive Link (R : α → β → Prop) : Option (Entry α) → Option (Entry β) → Prop where
  | none : Link R none none
  | some {k p a b} : R a b → Link R (some ⟨k,p,a⟩) (some ⟨k,p,b⟩)

inductive Aligned (R : α → β → Prop) : Trie α → Trie β → Prop where
  | vacant : Aligned R .vacant .vacant
  | tip {k p a b} : R a b → Aligned R (.tip ⟨k,p,a⟩) (.tip ⟨k,p,b⟩)
  | join {a b x y} : Aligned R a x → Aligned R b y → Aligned R (a.join b) (x.join y)

variable {R : α → β → Prop} {a b : Option (Entry α)} {u v : Option (Entry β)}
  {s : Trie α} {t : Trie β}

theorem Link.pick (p : Link R a u) (q : Link R b v) : Link R (Trie.pick a b) (Trie.pick u v) := by
  cases p with
  | none => exact q
  | some h => exact .some h

namespace Aligned

theorem mono (h : Aligned R s t) {S : α → β → Prop} (f : ∀ a b, R a b → S a b) :
    Aligned S s t := by
  induction h with
  | vacant => exact .vacant
  | tip e => exact .tip (f _ _ e)
  | join _ _ a b => exact .join a b

theorem child (h : Aligned R s t) (d : Bool) : Aligned R (s.child d) (t.child d) := by
  cases h with
  | vacant | tip => exact .vacant
  | join a b => cases d; exact a; exact b

theorem here (h : Aligned R s t) : Link R s.here t.here := by
  cases h with
  | vacant | join => exact .none
  | tip h => exact .some h

theorem endAt (h : Aligned R s t) (d : Bool) : Link R (s.endAt d) (t.endAt d) := by
  induction h with
  | vacant => exact .none
  | tip h => exact .some h
  | join _ _ a b => cases d; exact a.pick b; exact b.pick a

theorem read (h : Aligned R s t) (p : List Bool) : Link R (s.read p).1 (t.read p).1 := by
  induction p generalizing s t with
  | nil => exact h.here
  | cons d p ih => exact ih (h.child d)

theorem write (h : Aligned R s t) (w : Link R a u) (p : List Bool) :
    Aligned R (s.write a p).1 (t.write u p).1 := by
  induction p generalizing s t with
  | nil =>
    cases w with
    | none => exact .vacant
    | some e => exact .tip e
  | cons d p ih =>
    cases d
    · exact .join (ih (h.child false)) (h.child true)
    · exact .join (h.child false) (ih (h.child true))

theorem next (h : Aligned R s t) (d : Bool) (p : List Bool) :
    Link R (s.next d p).1 (t.next d p).1 := by
  induction p generalizing s t with
  | nil => exact h.here
  | cons b p ih =>
    have u := ih (h.child b)
    simp only [Trie.next]
    split
    · exact u.pick ((h.child (!d)).endAt d)
    · exact u

end Aligned
end Two.RAM
