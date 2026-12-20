module

public import Interval.FastResources
public import Interval.Endpoint

@[expose] public section

/-!
Occurrence tokens allow endpoint relabeling with multiplicities and
touching. The only operations on the time field of a token are comparison
and copying. The final theorem will not assume any bound on that field.
-/
namespace Interval.OrderedKeys

variable {τ : Domain}

structure Token (τ : Domain) where
  time : τ.T
  role : Nat
  slot : Nat
deriving DecidableEq

def finish (j : Job τ.T) : Token τ := ⟨j.r,0,j.key⟩
def start (j : Job τ.T) : Token τ := ⟨j.l,1,j.key⟩

def Token.before (x y : Token τ) : Prop :=
  x.time < y.time ∨ (x.time = y.time ∧ (x.role < y.role ∨
    (x.role = y.role ∧ x.slot < y.slot)))

instance : LT (Token τ) := ⟨Token.before⟩
instance : LE (Token τ) := ⟨fun x y => ¬Token.before y x⟩

instance (x y : Token τ) : Decidable (x < y) := by
  change Decidable (Token.before x y)
  unfold Token.before
  infer_instance

instance (x y : Token τ) : Decidable (x ≤ y) := by
  change Decidable (¬y < x)
  infer_instance

variable {x y z : Token τ} {i j : Job τ.T}

theorem Token.le_iff : x ≤ y ↔ ¬y < x := Iff.rfl

theorem Token.lt_iff : x < y ↔ Token.before x y := Iff.rfl

theorem Token.strict_trans (xy : x < y) (yz : y < z) : x < z := by
  rw [lt_iff, before] at xy yz ⊢
  rcases xy with l | ⟨eq,o⟩
  · rcases yz with r | ⟨same,_⟩
    · exact .inl (τ.chain l r)
    · exact .inl (same ▸ l)
  · rcases yz with r | ⟨same,p⟩
    · exact .inl (eq.symm ▸ r)
    · exact .inr ⟨eq.trans same, by omega⟩

theorem Token.irrefl (x : Token τ) : ¬x < x := by
  simp only [lt_iff, before]
  rintro (lt | ⟨_,bad⟩)
  · exact τ.irrefl _ lt
  · omega

theorem Token.weak (xy : x < y) : x ≤ y :=
  fun yx => x.irrefl (strict_trans xy yx)

theorem Token.eq (xy : x ≤ y) (yx : y ≤ x) : x = y := by
  have eq : x.time = y.time :=
    τ.antisymm (fun h => yx (.inl h)) (fun h => xy (.inl h))
  have rn : x.role = y.role := Nat.le_antisymm
    (Nat.le_of_not_lt fun h => xy (.inr ⟨eq.symm, .inl h⟩))
    (Nat.le_of_not_lt fun h => yx (.inr ⟨eq, .inl h⟩))
  have sn : x.slot = y.slot := Nat.le_antisymm
    (Nat.le_of_not_lt fun h => xy (.inr ⟨eq.symm, .inr ⟨rn.symm,h⟩⟩))
    (Nat.le_of_not_lt fun h => yx (.inr ⟨eq, .inr ⟨rn,h⟩⟩))
  cases x
  cases y
  congr

theorem Token.case_le (h : x ≤ y) : x < y ∨ x = y := by
  by_cases a : x < y
  · exact .inl a
  · exact .inr (Token.eq h a)

theorem Token.left (xy : x < y) (yz : y ≤ z) : x < z := by
  rcases Token.case_le yz with lt | rfl
  · exact strict_trans xy lt
  · exact xy

theorem Token.right (xy : x ≤ y) (yz : y < z) : x < z := by
  rcases Token.case_le xy with lt | rfl
  · exact strict_trans lt yz
  · exact yz

theorem Token.trans (xy : x ≤ y) (yz : y ≤ z) : x ≤ z :=
  fun bad => xy (Token.right yz bad)

theorem Token.self (x : Token τ) : x ≤ x := x.irrefl

theorem Token.gt (ne : x ≠ y) (no : ¬x < y) : y < x := by
  exact Decidable.byContradiction fun h => ne (Token.eq h no)

theorem Token.total (x y : Token τ) : x ≤ y ∨ y ≤ x := by
  by_cases h : x < y
  · exact .inl (Token.weak h)
  · exact .inr h

theorem Token.own (i : Job τ.T) : start i < finish i := Or.inl i.pos

theorem Token.compatible (i j : Job τ.T) : finish i < start j ↔ i.r ≤ j.l := by
  constructor
  · rintro (lt | ⟨eq,_⟩)
    · exact Domain.strict lt
    · change i.r = j.l at eq
      rw [eq]
      exact Domain.refl_le _
  · intro compat
    rcases Domain.le_cases compat with lt | eq
    · exact .inl lt
    · exact .inr ⟨eq, .inl Nat.zero_lt_one⟩

theorem Token.incompatible (i j : Job τ.T) (gt : j.l < i.r) : start j < finish i := Or.inl gt

abbrev SortedTokens (xs : List (Token τ)) : Prop := xs.Pairwise (· ≤ ·)

/-- A plain list insertion is used only when rebuilding a whole region. -/
def inject (x : Token τ) : List (Token τ) → List (Token τ)
  | [] => [x]
  | y :: ys => if x < y then x :: y :: ys else y :: inject x ys

theorem inject_perm (x : Token τ) (xs : List (Token τ)) : (inject x xs).Perm (x :: xs) := by
  induction xs with
  | nil => exact .refl _
  | cons y ys ih =>
    rw [inject]
    split
    · exact .refl _
    · exact (List.Perm.cons _ ih).trans (List.Perm.swap _ _ _)

theorem inject_sorted (x : Token τ) {xs : List (Token τ)} (ord : SortedTokens xs) :
    SortedTokens (inject x xs) := by
  induction xs with
  | nil => exact .cons (by simp) .nil
  | cons y ys ih =>
    obtain ⟨le, tail⟩ := List.pairwise_cons.mp ord
    rw [inject]
    split
    next xy =>
      refine .cons ?_ ord
      intro z m
      rcases List.mem_cons.mp m with rfl | m
      · exact Token.weak xy
      · exact Token.weak (Token.left xy (le z m))
    next xy =>
      refine .cons ?_ (ih tail)
      intro z m
      rcases List.mem_cons.mp ((inject_perm x ys).subset m) with rfl | m
      · exact xy
      · exact le z m

end Interval.OrderedKeys
