module
public import Planar.Credit

@[expose] public section

/-! A combinatorial part of the planar argument. The geometry supplies a
    circular interval for each per-edge usage predicate. The grouping and
    exception count below do not assume anything about the choice of gaps. -/
namespace Planar.Credit
variable {α β : Type}

theorem total_add (xs : List α) (f g : α → Nat) :
    total (fun x => f x + g x) xs = total f xs + total g xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [total, ih]; omega

theorem total_le (xs : List α) (f g : α → Nat) (h : ∀ x ∈ xs, f x ≤ g x) :
    total f xs ≤ total g xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a xs ih =>
    refine Nat.add_le_add (h a (by simp)) (ih ?_)
    exact fun x hx => h x (by simp [hx])

theorem total_scale (xs : List α) (c : Nat) (f : α → Nat) :
    total (fun x => c * f x) xs = c * total f xs := by
  induction xs with
  | nil => simp [total]
  | cons a xs ih => simp only [total, ih, Nat.mul_add]

theorem total_const (xs : List α) (c : Nat) :
    total (fun _ => c) xs = c * xs.length := by
  induction xs with
  | nil => simp [total]
  | cons a xs ih => simp [total, ih, Nat.mul_add, Nat.add_comm]

def toggles (p : α → Bool) (prev : Bool) : List α → Nat
  | [] => 0
  | x::xs => (if p x = prev then 0 else 1) + toggles p (p x) xs

def finalBit (p : α → Bool) (prev : Bool) : List α → Bool
  | [] => prev
  | x::xs => finalBit p (p x) xs

def Facial (p : α → Bool) (xs : List α) : Prop :=
  ∃ prev, toggles p prev xs ≤ 2

/-- A prefix, one interval and a suffix. The outer bit may be true,
    so the definition covers wrapping as well as empty or full sets. -/
def Interval (p : α → Bool) (xs : List α) : Prop :=
  ∃ u v w b, xs = u ++ v ++ w ∧
    (∀ x ∈ u, p x = b) ∧ (∀ x ∈ v, p x = !b) ∧ (∀ x ∈ w, p x = b)

theorem toggles_append (p : α → Bool) (prev : Bool) (xs ys : List α) :
    toggles p prev (xs ++ ys) = toggles p prev xs + toggles p (finalBit p prev xs) ys := by
  induction xs generalizing prev with
  | nil => simp [toggles, finalBit]
  | cons a xs ih => simp [toggles, finalBit, ih, Nat.add_assoc]

theorem toggles_const (p : α → Bool) (xs : List α) (b : Bool) (h : ∀ x ∈ xs, p x = b) :
    toggles p b xs = 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.forall_mem_cons] at h
    simp [toggles,h.1,ih h.2]

theorem toggles_uniform (p : α → Bool) (xs : List α) (prev b : Bool)
    (h : ∀ x ∈ xs, p x = b) : toggles p prev xs ≤ 1 := by
  cases xs with
  | nil => simp [toggles]
  | cons a xs =>
    simp only [List.forall_mem_cons] at h
    simp [toggles, h.1, toggles_const p xs b h.2]
    split <;> omega

theorem Interval.facial {p : α → Bool} {xs : List α} (h : Interval p xs) :
    Facial p xs := by
  obtain ⟨u,v,w,b,rfl,hu,hv,hw⟩ := h
  refine ⟨b, ?_⟩
  rw [toggles_append, toggles_append, toggles_const p u b hu]
  exact Nat.add_le_add (by simpa using toggles_uniform p v (finalBit p b u) (!b) hv)
    (toggles_uniform p w _ b hw)

def mixed (p : α → Bool) (xs : List α) : Nat :=
  if xs.any p && xs.any (fun x => !(p x)) then 1 else 0

theorem toggles_zero (p : α → Bool) (xs : List α) (b : Bool)
    (h : toggles p b xs = 0) : ∀ x ∈ xs, p x = b := by
  induction xs generalizing b with
  | nil => simp
  | cons a xs ih =>
    rw [toggles] at h
    split at h
    · rename_i he
      rw [he] at h
      simp only [List.forall_mem_cons]
      exact ⟨he,ih b (by omega)⟩
    · omega

theorem mixed_charge (p : α → Bool) (xs : List α) (b : Bool) :
    mixed p xs ≤ toggles p b xs := by
  unfold mixed
  split
  · rename_i h
    simp only [Bool.and_eq_true, List.any_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨u,hu,hu'⟩,⟨v,hv,hv'⟩⟩ := h
    have nz : toggles p b xs ≠ 0 := by
      intro hz
      have eq := toggles_zero p xs b hz
      have e := (eq u hu).trans (eq v hv).symm
      simp [hu',hv'] at e
    omega
  · exact Nat.zero_le _

theorem grouped_charge (p : α → Bool) (gs : List (List α)) (b : Bool) :
    total (mixed p) gs ≤ toggles p b gs.flatten := by
  induction gs generalizing b with
  | nil => exact Nat.le_refl _
  | cons g gs ih =>
    rw [List.flatten_cons, toggles_append]
    exact Nat.add_le_add (mixed_charge p g b) (ih _)

def splitCost (p : β → α → Bool) (es : List β) (g : List α) : Nat :=
  total (fun e => mixed (p e) g) es

theorem block_cuts (p : β → α → Bool) (gs : List (List α)) (es : List β)
    (h : ∀ e ∈ es, Interval (p e) gs.flatten) :
    total (splitCost p es) gs ≤ 2 * es.length := by
  induction es with
  | nil =>
    change total (fun _ => 0) gs ≤ _
    simp [total_const]
  | cons e es ih =>
    simp only [List.forall_mem_cons] at h
    obtain ⟨b,hb⟩ := h.1.facial
    have bound := Nat.le_trans (grouped_charge (p e) gs b) hb
    have tail := ih h.2
    change total (fun g => mixed (p e) g + splitCost p es g) gs ≤ _
    rw [total_add,List.length_cons]
    omega

theorem split_witness (p : β → α → Bool) (es : List β) (g : List α)
    {e : β} {u v : α} (he : e ∈ es) (hu : u ∈ g) (hv : v ∈ g)
    (used : p e u = true) (missed : p e v = false) :
    1 ≤ splitCost p es g := by
  have m : mixed (p e) g = 1 := by
    have l : g.any (p e) = true := List.any_eq_true.mpr ⟨u,hu,used⟩
    have r : g.any (fun x => !(p e x)) = true :=
      List.any_eq_true.mpr ⟨v,hv,by simp [missed]⟩
    simp [mixed, l, r]
  induction es with
  | nil => simp at he
  | cons x es ih =>
    change 1 ≤ mixed (p x) g + splitCost p es g
    rcases List.mem_cons.mp he with h | h
    · subst x; omega
    · have := ih h; omega

end Planar.Credit
