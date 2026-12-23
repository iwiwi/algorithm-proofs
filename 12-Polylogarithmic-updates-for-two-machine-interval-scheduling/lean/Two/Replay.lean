module
public import Two.Interpreter

@[expose] public section

namespace Two.RAM
open Machine Datum

variable {width : Nat} {α : Type} [LE α] [DecidableLE α]

private theorem dispatch_valid {go : Code → Datum α → Option (Datum α × Nat)}
    (sound : ∀ {p a b t}, go p a = some (b,t) → Executes width p a b t)
    {p a b t} (e : dispatch width go p a = some (b,t)) : Executes width p a b t := by
  unfold dispatch at e
  split at e
  all_goals try contradiction
  all_goals try
    have r := Option.some.inj e
    have x : _ = b := congrArg Prod.fst r
    have y : _ = t := congrArg Prod.snd r
    rw [←x,←y]
    first | exact .copy | exact .nil | exact .lit | exact .left | exact .right
          | exact .nullYes | exact .nullNo (by assumption) | exact .order
          | exact .math | exact .empty | exact .get | exact .set | exact .seek
  all_goals
    simp only [Bind.bind, Option.bind_eq_some_iff, Option.pure_def] at e
    obtain ⟨⟨x,i⟩,h,r⟩ := e
  · obtain ⟨⟨y,j⟩,g,a⟩ := r
    cases Option.some.inj a
    exact .both (sound h) (sound g)
  · obtain ⟨⟨y,j⟩,g,a⟩ := r
    cases Option.some.inj a
    exact .seq (sound h) (sound g)
  all_goals
    split at r <;> try contradiction
    rename_i he
    cases he
  · split at r
    · rename_i q
      rw [q] at h
      obtain ⟨⟨y,j⟩,g,w⟩ := Option.bind_eq_some_iff.mp r
      cases Option.some.inj w
      exact .yes (sound h) (sound g)
    split at r
    · rename_i q
      rw [q] at h
      obtain ⟨⟨y,j⟩,g,w⟩ := Option.bind_eq_some_iff.mp r
      cases Option.some.inj w
      exact .no (sound h) (sound g)
    contradiction
  all_goals
    split at r
    · rename_i q
      rw [q] at h
      first
      | cases Option.some.inj r
        exact .stop (sound h)
      | obtain ⟨⟨y,j⟩,g,w⟩ := Option.bind_eq_some_iff.mp r
        cases Option.some.inj w
        first | exact .pathDone (sound h) (sound g) | exact .forkDone (sound h) (sound g)
    split at r
    · contradiction
    rename_i e
    rw [Decidable.of_not_not e] at h
    obtain ⟨⟨y,j⟩,g,w⟩ := Option.bind_eq_some_iff.mp r
  · cases Option.some.inj w
    exact .more (sound h) (sound g)
  · obtain ⟨⟨z,k⟩,q,u⟩ := Option.bind_eq_some_iff.mp w
    obtain ⟨⟨v,l⟩,p,d⟩ := Option.bind_eq_some_iff.mp u
    cases Option.some.inj d
    exact .pathStep (sound h) (sound g) (sound q) (sound p)
  split at w <;> try contradiction
  rename_i e
  cases e
  obtain ⟨⟨z,k⟩,q,u⟩ := Option.bind_eq_some_iff.mp w
  obtain ⟨⟨v,m⟩,p,d⟩ := Option.bind_eq_some_iff.mp u
  obtain ⟨⟨x,l⟩,i,b⟩ := Option.bind_eq_some_iff.mp d
  cases Option.some.inj b
  exact .forkStep (sound h) (sound g) (sound q) (sound p) (sound i)

/-- A successful call of the interpreter is an execution with exactly the
reported cost, even if the guard was smaller than the total work. -/
theorem interpret_valid {d : Nat} {p} {a b : Datum α} {t} (e : interpret width d p a = some (b,t)) :
    Executes width p a b t := by
  induction d generalizing p a b t with
  | zero => contradiction
  | succ d ih => exact dispatch_valid (fun h => ih h) e

/-- The recursion guard need only dominate the height of an execution.
Using the total cost plus one is always sufficient. -/
theorem executable {p} {a b : Datum α} {t} :
    Executes width p a b t ↔ interpret width (t+1) p a = some (b,t) :=
  ⟨fun r => r.replay (Nat.le_refl t),interpret_valid⟩

end Two.RAM
