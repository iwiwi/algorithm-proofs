module
public import Planar.HFinite

@[expose] public section

namespace Planar.SCPU.Heap
variable {K n : Nat} {p q r c : Cmd} {s t : State} {i : Nat}

theorem book_mem (p : Cmd) : p ∈ book p := by cases p <;> exact List.mem_cons_self
theorem book_size (p : Cmd) : (book p).length ≤ codeSize p := by
  induction p with
  | op f => cases f <;> simp [book,codeSize] <;> omega
  | _ => simp only [book,List.length_cons,List.length_append,codeSize];omega

theorem book_closed (a : c ∈ book p) (b : q ∈ book c) : q ∈ book p := by
  induction p with
  | op f =>
    rw [book,List.mem_singleton] at a;subst c;exact b
  | seq x y l r | both x y l r | walk x y l r =>
    simp only [book,List.mem_cons,List.mem_append] at a
    rcases a with eq|ax|ay
    · subst c;exact b
    · exact List.mem_cons_of_mem _ (List.mem_append.mpr (.inl (l ax)))
    exact List.mem_cons_of_mem _ (List.mem_append.mpr (.inr (r ay)))
  | test x y z l r u =>
    simp only [book,List.mem_cons,List.mem_append] at a
    rcases a with eq|(ax|ay)|az
    · subst c;exact b
    · simp only [book,List.mem_cons,List.mem_append]
      exact .inr (.inl (.inl (l ax)))
    · simp only [book,List.mem_cons,List.mem_append]
      exact .inr (.inl (.inr (r ay)))
    exact List.mem_cons_of_mem _ (List.mem_append.mpr (.inr (u az)))

def Save.known (c : Cmd) : Save → Prop
  | .next q | .also q _ | .one q _ | .merge q .. => q ∈ book c
  | .check q r _ => q ∈ book c ∧ r ∈ book c
  | .enter p q | .two p q .. => Cmd.walk p q ∈ book c
  | .pair _ => True

def StackCode (c : Cmd) (l : List Save) := ∀ f ∈ l, f.known c

theorem StackCode.cons {l : List Save} {f : Save} :
    StackCode c (f::l) ↔ f.known c ∧ StackCode c l := by simp [StackCode]

def CodeAt (c : Cmd) : State → Prop
  | .run _ _ p l => p ∈ book c ∧ StackCode c l
  | .ret _ _ l => StackCode c l

theorem child_walk (a : Cmd.walk p q ∈ book c) : p ∈ book c ∧ q ∈ book c :=
  ⟨book_closed a (by simp only [book,List.mem_cons,List.mem_append];exact .inr (.inl (book_mem _))),
   book_closed a (by simp only [book,List.mem_cons,List.mem_append];exact .inr (.inr (book_mem _)))⟩

theorem CodeAt.tick (a : CodeAt c s) (u : s.tick K = some (t,n)) : CodeAt c t := by
  cases s with
  | run x i f l =>
    obtain ⟨m,d⟩ := a
    cases f with
    | op f =>
      rw [←(Prod.mk.inj (Option.some.inj u)).1];exact d
    | seq p q | both p q =>
      rw [←(Prod.mk.inj (Option.some.inj u)).1]
      refine ⟨book_closed m ?_,StackCode.cons.mpr ⟨book_closed m ?_,d⟩⟩
      · simp only [book,List.mem_cons,List.mem_append];exact .inr (.inl (book_mem _))
      simp only [book,List.mem_cons,List.mem_append];exact .inr (.inr (book_mem _))
    | test p q r =>
      rw [←(Prod.mk.inj (Option.some.inj u)).1]
      refine ⟨book_closed m ?_,StackCode.cons.mpr ⟨⟨book_closed m ?_,book_closed m ?_⟩,d⟩⟩
      · simp only [book,List.mem_cons,List.mem_append];exact .inr (.inl (.inl (book_mem _)))
      · simp only [book,List.mem_cons,List.mem_append];exact .inr (.inl (.inr (book_mem _)))
      simp only [book,List.mem_cons,List.mem_append];exact .inr (.inr (book_mem _))
    | walk p q =>
      rw [←(Prod.mk.inj (Option.some.inj u)).1]
      exact ⟨(child_walk m).1,StackCode.cons.mpr ⟨m,d⟩⟩
  | ret x i l =>
    cases l with
    | nil => contradiction
    | cons f l =>
      obtain ⟨m,d⟩ := StackCode.cons.mp a
      cases f with
      | next q | one q _ | merge q _ _ =>
        rw [←(Prod.mk.inj (Option.some.inj u)).1];exact ⟨m,d⟩
      | also q _ =>
        rw [←(Prod.mk.inj (Option.some.inj u)).1]
        exact ⟨m,StackCode.cons.mpr ⟨True.intro,d⟩⟩
      | pair =>
        rw [←(Prod.mk.inj (Option.some.inj u)).1];exact d
      | check q r j =>
        rw [←(Prod.mk.inj (Option.some.inj u)).1]
        refine ⟨?_,d⟩
        split
        · exact m.2
        exact m.1
      | two p q f j =>
        rw [←(Prod.mk.inj (Option.some.inj u)).1]
        exact ⟨m,StackCode.cons.mpr ⟨(child_walk m).2,d⟩⟩
      | enter p q =>
        rw [State.tick] at u
        split at u
        · rw [←(Prod.mk.inj (Option.some.inj u)).1];exact ⟨(child_walk m).2,d⟩
        split at u
        · rw [←(Prod.mk.inj (Option.some.inj u)).1]
          exact ⟨m,StackCode.cons.mpr ⟨(child_walk m).2,d⟩⟩
        rw [←(Prod.mk.inj (Option.some.inj u)).1]
        exact ⟨m,StackCode.cons.mpr ⟨m,d⟩⟩

end Planar.SCPU.Heap
