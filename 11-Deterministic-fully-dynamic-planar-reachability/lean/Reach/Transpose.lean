module
public import Reach.Rates

@[expose] public section

/-! Transpose the loops over sources and slices and restrict
the new inner loop to its candidate list. A generic argument
covers multiplicities as well as membership. -/
namespace Reach.Code
variable {A B C : Type}

def byRow (f : A → B → List C) (xs : List A) (ys : List B) :=
  xs.flatMap (fun x => ys.flatMap (f x))

def byCol (f : A → B → List C) (xs : B → List A) (ys : List B) :=
  ys.flatMap (fun y => (xs y).flatMap (fun x => f x y))

theorem switch (f : A → B → List C) (xs : List A) (ys : List B) :
    (byRow f xs ys).length = (byCol f (fun _ => xs) ys).length := by
  have part (x : A) (L : List A) (M : List B) :
      (byCol f (fun _ => x::L) M).length =
      (M.flatMap (f x)).length + (byCol f (fun _ => L) M).length := by
    induction M with
    | nil => rfl
    | cons y M ih =>
      simp only [byCol,List.flatMap_cons,List.length_append] at *
      omega
  induction xs with
  | nil =>
    have e : byCol f (fun _ => []) ys = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      simp [byCol]
    rw [e]; rfl
  | cons x xs ih =>
    rw [part]
    change ((ys.flatMap (f x))++byRow f xs ys).length = _
    rw [List.length_append,ih]

theorem listed (f : A → List C) {l r : List A} (h : l.Sublist r) :
    (l.flatMap f).length ≤ (r.flatMap f).length := by
  induction h with
  | slnil => exact Nat.le_refl _
  | cons _ _ ih =>
    rw [List.flatMap_cons,List.length_append]
    exact Nat.le_trans ih (Nat.le_add_left _ _)
  | cons_cons _ _ ih =>
    rw [List.flatMap_cons,List.flatMap_cons,List.length_append,List.length_append]
    exact Nat.add_le_add_left ih _

variable {f : A → B → List C} {l : List A} {r : B → List A} {ys : List B}

theorem fewer (h : ∀ y, y ∈ ys → (r y).Sublist l) (f : A → B → List C) :
    (byCol f r ys).length ≤ (byRow f l ys).length := by
  rw [switch]
  unfold byCol
  induction ys with
  | nil => exact Nat.le_refl _
  | cons y ys ih =>
    rw [List.flatMap_cons,List.flatMap_cons,List.length_append,List.length_append]
    exact Nat.add_le_add (listed _ (h _ (.head _))) (ih fun _ m => h _ (.tail _ m))

theorem same {z : C} (h : ∀ y, y ∈ ys → (r y).Sublist l)
    (u : ∀ y, y ∈ ys → ∀ x, x ∉ r y → f x y = []) :
    z ∈ byCol f r ys ↔ z ∈ byRow f l ys := by
  simp only [byCol,byRow,List.mem_flatMap]
  constructor
  · rintro ⟨y,m,x,w,t⟩
    exact ⟨x,(h y m).subset w,y,m,t⟩
  rintro ⟨x,_,y,m,t⟩
  have q : x ∈ r y := by
    apply Classical.byContradiction
    intro n
    rw [u y m x n] at t
    contradiction
  exact ⟨y,m,x,q,t⟩

end Reach.Code
