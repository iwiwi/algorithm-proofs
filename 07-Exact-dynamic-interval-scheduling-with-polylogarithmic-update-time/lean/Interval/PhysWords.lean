module

public import Interval.PhysFields

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Width
open OrderedKeys (Token Tree Slots finish)
variable {τ : Domain}

namespace Phys

/-- Record-field bounds stated without reference to the logical
frame stack. An endpoint is an immutable key of the comparison model. -/
def Sizes (n : Nat) : Tree τ → Prop
  | .empty => True
  | .node k _ l r => k ≤ 2*n ∧ Sizes n l ∧ Sizes n r

theorem small_sizes {n : Nat} {t : Tree τ} (a : t.balanced) (s : t.size ≤ 2*n) : Sizes n t := by
  induction t with
  | empty => trivial
  | node k _ _ _ il ir =>
    have := a.1
    rw [Tree.size] at s
    exact ⟨s,il a.2.2.2.1 (by omega),ir a.2.2.2.2 (by omega)⟩

theorem independent_length {xs ys : Pool τ.T} (a : Independent xs ys) :
    ys.length ≤ xs.length := by
  induction ys generalizing xs with
  | nil => exact Nat.zero_le _
  | cons y ys ih =>
    obtain ⟨incl,all⟩ := a
    obtain ⟨left,right,rfl⟩ := List.mem_iff_append.mp (incl (List.mem_cons_self ..))
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp all
    have less : ys ⊆ left++right := by
      intro i hi
      have elem := incl (List.mem_cons_of_mem y hi)
      simp only [List.mem_append,List.mem_cons] at elem ⊢
      rcases elem with a | rfl | b
      · exact .inl a
      · rcases head i hi with x|x <;> exact (x i.pos).elim
      · exact .inr b
    have := ih ⟨less,tail⟩
    simp only [List.length_append,List.length_cons] at this ⊢
    omega

structure Words (n : Nat) (q : State τ) : Prop where
  clean : Clean (boundFor n) q.mem
  stack : q.ctl.stack.prior q.mem.length ∧ Atom (boundFor n) q.ctl.stack
  tokens : Tokens n q.ctl.tree
  sizes : Sizes n q.ctl.tree
  entries : Entries n q.ctl.slots
  clock : q.age < n
  base : q.seed ≤ 1+14000000000000*n
  delta : q.delta < 1+14000000000000*n
  cached : q.cached ≤ n
  volume : outstanding q ≤ 150000000000000*n

variable {w : Params} {q : State τ} {u : Store τ} {xs : Pool τ.T}
  {es : List (Edit τ.T)} {a : Nat}

theorem words_ok (i : Invariant w u xs es a) (small : Narrow w)
    (rep : Matches w.n q u) (shape : Shape w.w u.core.slots) (f : HostFields w.n u.core) :
    Words w.n q := by
  obtain ⟨_,_,_,_,act,_⟩ := i.ledger
  have room := old_data i small rep.resident shape
  have size := act.size
  have age := i.young
  obtain ⟨ys,pack,eq⟩ := i.answer.1
  have cache := Nat.le_trans (independent_length pack) act.valid.2.1
  rw [eq] at cache
  refine ⟨rep.clean,⟨rep.ctl.root.prior,atom_frame rep.ctl.root _⟩,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [rep.ctl.tree]; exact f.tokens
  · rw [rep.ctl.tree]; exact small_sizes act.balanced (by omega)
  · rw [rep.ctl.slots]; exact f.entries
  · rw [rep.age]; exact age
  · rw [rep.seed]; exact i.seed
  · rw [rep.delta]; exact i.small
  · rw [rep.cache]; exact cache
  · rw [outstanding,rep.ctl.host]; exact room

end Phys
end Interval.Live
