module
public import Two.PathCopy

@[expose] public section
namespace Two.RAM.Trie

variable {α : Type} {p : List Bool} {t : Trie α} {d : Bool}
  {a b : Option (Entry α)} {ok left right : List Bool → Prop}

/-- A selected entry has an admissible path, and that path precedes all
admissible paths in the specified direction. -/
def Choice (d : Bool) (t : Trie α) (ok : List Bool → Prop) (a : Option (Entry α)) : Prop :=
  (a = none ∧ ∀ p, ok p → t.find p = none) ∨
  ∃ e p, a = some e ∧ ok p ∧ t.find p = some e ∧
    ∀ q v, ok q → t.find q = some v → Ahead d p q

theorem split_front (b d : Bool) : b=d ∨ b=(!d) := by cases b <;> cases d <;> simp

theorem combine (r : t.here = none)
    (l : ∀ p, ok (d::p) ↔ left p) (h : ∀ p, ok ((!d)::p) ↔ right p)
    (i : Choice d (t.child d) left a) (j : Choice d (t.child (!d)) right b) :
    Choice d t ok (pick a b) := by
  rcases i with ⟨rfl,x⟩|⟨e,p,rfl,k,m,n⟩
  · rcases j with ⟨rfl,y⟩|⟨e,p,rfl,k,m,n⟩
    · left
      refine ⟨rfl,fun p z => ?_⟩
      cases p with
      | nil => exact r
      | cons c p =>
        rcases split_front c d with e|e
        · subst c; exact x _ ((l _).mp z)
        · subst c; exact y _ ((h _).mp z)
    · right
      refine ⟨e,(!d)::p,rfl,(h _).mpr k,m,fun q v w u => ?_⟩
      cases q with
      | nil => rw [show t.find [] = none from r] at u; contradiction
      | cons c q =>
        rcases split_front c d with g|g
        · subst c; rw [find_cons,x _ ((l _).mp w)] at u; contradiction
        · subst c; exact front.mpr (n _ _ ((h _).mp w) u)
  · right
    refine ⟨e,d::p,rfl,(l _).mpr k,m,fun q v w u => ?_⟩
    cases q with
    | nil => rw [show t.find [] = none from r] at u; contradiction
    | cons c q =>
      rcases split_front c d with g|g
      · subst c; exact front.mpr (n _ _ ((l _).mp w) u)
      · subst c; exact diverge

theorem vacuous (d : Bool) (ok : List Bool → Prop) :
    Choice d (Trie.vacant : Trie α) ok none :=
  .inl ⟨rfl,fun _ _ => vacant_find _⟩

theorem Ready.endAt (r : Ready t) (d : Bool) :
    Choice d t (fun _ => True) (t.endAt d) := by
  induction r with
  | empty => exact vacuous ..
  | tip e =>
    refine .inr ⟨e,[],rfl,trivial,rfl,fun q v _ h => ?_⟩
    cases q with
    | nil => rfl
    | cons b q => simp [Trie.child] at h
  | @join l s _ _ x y =>
    cases d
    · exact combine (t:=Trie.join l s) rfl (fun _ => Iff.rfl) (fun _ => Iff.rfl) x y
    · exact combine (t:=Trie.join l s) rfl (fun _ => Iff.rfl) (fun _ => Iff.rfl) y x

theorem Ready.dropHere (r : Ready t) (d : Bool) :
    Choice d t (Ahead d []) t.here := by
  cases r with
  | empty => exact vacuous ..
  | tip e =>
    refine .inr ⟨e,[],rfl,rfl,rfl,fun _ _ h _ => h⟩
  | join l r =>
    refine .inl ⟨rfl,fun p h => ?_⟩
    cases p with
    | nil => rfl
    | cons a p => simp [Ahead,ordered] at h

theorem Ready.next (r : Ready t) (d : Bool) (p : List Bool) :
    Choice d t (Ahead d p) (Trie.next d t p).1 := by
  induction p generalizing t with
  | nil => exact r.dropHere d
  | cons a p ih =>
    cases r with
    | empty =>
      refine .inl ⟨?_,fun _ _ => vacant_find _⟩
      rcases ih (t:=.vacant) .empty with ⟨h,_⟩|⟨e,q,_,_,u,_⟩
      · simp [Trie.next,Trie.child,h,pick,Trie.endAt]
      · simp at u
    | tip e =>
      left
      refine ⟨?_,fun q u => ?_⟩
      · rcases ih (t:=.vacant) .empty with ⟨h,_⟩|⟨e,q,_,_,u,_⟩
        · simp [Trie.next,Trie.child,h,pick,Trie.endAt]
        · simp at u
      · cases q with
        | nil => simp [Ahead,ordered] at u
        | cons b q => simp [Trie.child]
    | @join l s rl rr =>
      have v : Ready (Trie.join l s) := .join rl rr
      rcases split_front a d with eq|eq
      · subst a
        simp only [Trie.next,ite_true]
        exact combine (t:=Trie.join l s) rfl (fun _ => front)
          (fun _ => iff_true_intro diverge) (ih (v.child _)) ((v.child _).endAt _)
      · subst a
        have x : (!d) ≠ d := by cases d <;> decide
        simp only [Trie.next,ite_eq_right x]
        have y : Choice d ((Trie.join l s).child d) (fun _ => False) none :=
          .inl ⟨rfl,fun _ h => h.elim⟩
        exact combine (t:=Trie.join l s) rfl (fun _ => iff_false_intro diverge')
          (fun _ => front) y (ih (v.child _))

end Two.RAM.Trie
