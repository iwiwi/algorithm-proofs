module

public import Two.Correspondence

@[expose] public section
namespace Two.Ordered

open RAM

variable {α : Type} [LE α] [DecidableLE α] [Std.IsLinearOrder α]

/-- Every ranked run lifts at the identical charge, instruction for
instruction. Comparison is the only case that needs the order lemma. -/
theorem lift_run {width : Nat} {xs : List α} {p : Machine.Code} {a b : Value} {t : Nat}
    (r : Run width p a b t) {x : Datum α} (h : Rel xs a x) :
    ∃ y, Executes width p x y t ∧ Rel xs b y := by
  induction r generalizing x with
  | copy => exact ⟨_,.copy,h⟩
  | nil => exact ⟨_,.nil,.nil⟩
  | lit => exact ⟨_,.lit,.num⟩
  | left => cases h with | pair a _ => exact ⟨_,.left,a⟩
  | right => cases h with | pair _ b => exact ⟨_,.right,b⟩
  | nullYes => cases h; exact ⟨_,.nullYes,.num⟩
  | nullNo e => exact ⟨_,.nullNo (h.nonempty e),.num⟩
  | order =>
    cases h; rename_i f g
    cases f with
    | sym m e =>
      cases g with
      | sym _ w =>
        simp only [e,w,rank_le m]
        exact ⟨_,.order,.num⟩
  | math =>
    cases h; rename_i f g
    cases f; cases g
    exact ⟨_,.math,.num⟩
  | empty => exact ⟨_,.empty,.store .vacant⟩
  | @get d i =>
    cases h; rename_i f g
    cases g
    cases f with
    | dict _ l e =>
      obtain ⟨w,q⟩ := Rel.get (l.mono e) i
      rw [q]
      exact ⟨_,.get,w⟩
  | @set d i v =>
    cases h; rename_i f g
    cases g; rename_i n a
    cases n
    cases f with
    | dict _ l e =>
      obtain ⟨w,q⟩ := Rel.set (l.mono e) i a
      rw [q]
      exact ⟨_,.set,w⟩
  | @seek rev d i j =>
    cases h; rename_i f g
    cases g; rename_i n m
    cases n; cases m
    cases f with
    | dict _ l e =>
      obtain ⟨w,q⟩ := Rel.seek (l.mono e) rev i j
      rw [q]
      exact ⟨_,.seek,w⟩
  | both _ _ ih jh =>
    obtain ⟨_,u,m⟩ := ih h
    obtain ⟨_,v,n⟩ := jh h
    exact ⟨_,.both u v,.pair m n⟩
  | seq _ _ ih jh =>
    obtain ⟨_,u,m⟩ := ih h
    obtain ⟨_,v,n⟩ := jh m
    exact ⟨_,.seq u v,n⟩
  | yes _ _ ih jh =>
    obtain ⟨_,u,m⟩ := ih h
    cases m
    obtain ⟨_,v,n⟩ := jh h
    exact ⟨_,.yes u v,n⟩
  | no _ _ ih jh =>
    obtain ⟨_,u,m⟩ := ih h
    cases m
    obtain ⟨_,v,n⟩ := jh h
    exact ⟨_,.no u v,n⟩
  | stop _ ih =>
    obtain ⟨_,u,m⟩ := ih h
    cases m; rename_i a b
    cases a
    exact ⟨_,.stop u,b⟩
  | more _ _ ih jh =>
    obtain ⟨_,u,m⟩ := ih h
    cases m; rename_i a b
    cases a
    obtain ⟨_,v,n⟩ := jh b
    exact ⟨_,.more u v,n⟩
  | pathDone _ _ ih jh =>
    obtain ⟨_,u,m⟩ := ih h
    cases m
    obtain ⟨_,v,n⟩ := jh h
    exact ⟨_,.pathDone u v,n⟩
  | forkDone _ _ ih jh =>
    obtain ⟨_,u,m⟩ := ih h
    cases m
    obtain ⟨_,v,n⟩ := jh h
    exact ⟨_,.forkDone u v,n⟩
  | pathStep _ _ _ _ ih jh kh lh =>
    obtain ⟨_,t,c⟩ := ih h
    cases c
    obtain ⟨_,u,m⟩ := jh h
    obtain ⟨_,v,n⟩ := kh m
    obtain ⟨_,w,a⟩ := lh (.pair h n)
    exact ⟨_,.pathStep t u v w,a⟩
  | forkStep _ _ _ _ _ ih jh kh lh mh =>
    obtain ⟨_,t,c⟩ := ih h
    cases c
    obtain ⟨_,u,d⟩ := jh h
    cases d; rename_i i j
    obtain ⟨_,v,m⟩ := kh i
    obtain ⟨_,w,n⟩ := lh j
    obtain ⟨_,b,a⟩ := mh (.pair h (.pair m n))
    exact ⟨_,.forkStep t u v w b,a⟩

end Two.Ordered
