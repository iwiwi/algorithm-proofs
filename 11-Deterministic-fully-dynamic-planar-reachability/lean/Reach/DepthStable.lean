module
public import Reach.DepthCost

@[expose] public section

/-! Persistent dictionary facts for nested calls. Only the closing frame of a vertex overwrites its preliminary record. -/
namespace Reach.DF
open Alg Word
variable {I J : Type} {Γ : Env I} {Δ : Env J} {π : J → I}
  {V X Y : Type} {E L R : Wave.Arcs} {c k i j x y z p u v w : Nat}
variable {S T U A D : State} {q : Job} {r : Stack}

theorem has_save {d : Info} : has (save S x d) y ↔ x=y ∨ has S y := by
  simp only [has,Wave.marked,save,Tree.save,Tree.get_set]
  by_cases h : x=y <;> simp [h]

theorem note_save {d : Info} : note (save S x d) x = d := by
  simp [note,save,Tree.save,Tree.get_set]

theorem note_else {d : Info} (h : x≠y) : note (save S x d) y = note S y := by
  simp [note,save,Tree.save,Tree.get_set,h]

structure Persists (S T : State) : Prop where
  mono : S.2 ≤ T.2
  hasIt : ∀ {x}, has S x → has T x
  eq : ∀ {x}, has S x → note T x = note S x

theorem Persists.trans (a : Persists S T) (b : Persists T U) : Persists S U :=
  ⟨Nat.le_trans a.mono b.mono,fun h => b.hasIt (a.hasIt h),
    fun h => (b.eq (a.hasIt h)).trans (a.eq h)⟩

theorem add_new (d : Info) (k : ¬has S x) : Persists S (save S x d) :=
  ⟨Nat.le_succ _,fun h => has_save.mpr (.inr h),fun h => note_else (by rintro rfl; contradiction)⟩

theorem Run.keeps (h : Run E S L T) : Persists S T := by
  induction h with
  | nil => exact ⟨Nat.le_refl _,fun t => t,fun _ => rfl⟩
  | skip _ _ ih => exact ih
  | @take S R T U p x h _ _ a b =>
    have u := (add_new (p,S.2,S.2) h).trans a
    apply Persists.trans _ b
    refine ⟨Nat.le_trans u.mono (Nat.le_succ _),fun k => has_save.mpr (.inr (u.hasIt k)),?_⟩
    intro y k
    exact (note_else (x:=x) (y:=y) (by rintro rfl; contradiction)).trans (u.eq k)

theorem Run.pre_old (h : Run E S L T) (k : has S x) : pre T x = pre S x := by
  rw [pre,h.keeps.eq k]; rfl

theorem emerged (a : Run E (enter S p x) (next E x) U)
    (b : Run E (leave U p x S.2) R T) : S.2+1 ≤ U.2 ∧ U.2+1 ≤ T.2 ∧
      has T x ∧ note T x = (p,S.2,U.2) := by
  have m : has (leave U p x S.2) x := has_save.mpr (.inl rfl)
  exact ⟨a.keeps.mono,b.keeps.mono,b.keeps.hasIt m,(b.keeps.eq m).trans note_save⟩

theorem first_fresh (_a : Run E (enter S p x) (next E x) U)
    (b : Run E (leave U p x S.2) R T) (k : new (enter S p x) U y) :
    new S T y ∧ note T y = note U y := by
  have m : has (leave U p x S.2) y := has_save.mpr (.inr k.2)
  exact ⟨⟨fun h => k.1 (has_save.mpr (.inr h)),b.keeps.hasIt m⟩,
    (b.keeps.eq m).trans (note_else (fun e => k.1 (has_save.mpr (.inl e))))⟩

theorem rest_fresh (a : Run E (enter S p x) (next E x) U)
    (k : new (leave U p x S.2) T y) : new S T y :=
  ⟨fun h => k.1 (has_save.mpr (.inr (a.keeps.hasIt (has_save.mpr (.inr h))))),k.2⟩

theorem split (h : new S T y) (U : State) (p x : Nat) :
    x=y ∨ new (enter S p x) U y ∨ new (leave U p x S.2) T y := by
  by_cases k : x=y
  · exact .inl k
  have t : ¬has (enter S p x) y := fun g => (has_save.mp g).elim k h.1
  by_cases u : has U y
  · exact .inr (.inl ⟨t,u⟩)
  exact .inr (.inr ⟨fun v => (has_save.mp v).elim k u,h.2⟩)

end Reach.DF
