module

public import Convolution.Ops

@[expose] public section
set_option autoImplicit false

/-!
A small library for working with finite sums in the absence of external packages.
The two versions use natural numbers for work and signed integers for data.
-/

namespace MSSC
variable {A B C : Type} {xs ys : List A} {zs : List B}

def total (xs : List A) (f : A → Int) := (xs.map f).sum

section
variable {f g : A → Nat} {b : Nat}

@[simp] theorem mass_nil (f : A → Nat) : mass [] f = 0 := rfl

@[simp] theorem mass_cons (x : A) (l : List A) (f : A → Nat) :
    mass (x :: l) f = f x + mass l f := by simp [mass]

@[simp] theorem mass_append (l r : List A) (f : A → Nat) :
    mass (l ++ r) f = mass l f + mass r f := by simp [mass, List.sum_append]

theorem mass_congr (h : ∀ x ∈ xs, f x = g x) : mass xs f = mass xs g := by
  unfold mass
  rw [List.map_congr_left h]

theorem mass_perm (h : xs.Perm ys) (f : A → Nat) : mass xs f = mass ys f := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y l => simp only [mass_cons]; omega
  | trans _ _ i j => exact i.trans j

@[simp] theorem mass_map (l : List A) (p : A → B) (f : B → Nat) :
    mass (l.map p) f = mass l (fun x => f (p x)) := by
  simp [mass, Function.comp_def]

@[simp] theorem mass_flatMap (l : List A) (p : A → List B) (f : B → Nat) :
    mass (l.flatMap p) f = mass l (fun x => mass (p x) f) := by
  induction l <;> simp [*]

@[simp] theorem mass_cross (l : List A) (r : List B) (f : A × B → Nat) :
    mass (cross l r) f = mass l (fun x => mass r (fun y => f (x,y))) := by
  simp [cross]

@[simp] theorem mass_zero (l : List A) : mass l (fun _ => 0) = 0 := by
  induction l <;> simp [*]

theorem mass_vanish (h : ∀ x ∈ xs, f x = 0) : mass xs f = 0 :=
  (mass_congr (g := fun _ => 0) h).trans (mass_zero _)

theorem mass_const (l : List A) (v : Nat) : mass l (fun _ => v) = l.length * v := by
  induction l <;> simp [*, Nat.add_mul, Nat.add_comm]

theorem mass_add (l : List A) (f g : A → Nat) :
    mass l (fun x => f x + g x) = mass l f + mass l g := by
  induction l <;> simp [*] <;> omega

theorem mass_mul_left (l : List A) (v : Nat) (f : A → Nat) :
    mass l (fun a => v * f a) = v * mass l f := by
  induction l <;> simp [*, Nat.mul_add]

theorem mass_mul_right (l : List A) (f : A → Nat) (v : Nat) :
    mass l (fun a => f a * v) = mass l f * v := by
  induction l <;> simp [*, Nat.add_mul]

theorem mass_swap (l : List A) (r : List B) (h : A → B → Nat) :
    mass l (fun x => mass r (h x)) = mass r (fun y => mass l (fun x => h x y)) := by
  induction l <;> simp [*, mass_add]

theorem mass_mul (l : List A) (r : List B) (f : A → Nat) (g : B → Nat) :
    mass l f * mass r g = mass l (fun x => mass r (fun y => f x * g y)) := by
  simp only [mass_mul_left, mass_mul_right]

theorem mass_filter (l : List A) (p : A → Bool) (f : A → Nat) :
    mass (l.filter p) f = mass l (fun a => if p a then f a else 0) := by
  induction l with
  | nil => rfl
  | cons x l ih => cases hx : p x <;> simp [hx, ih]

theorem mass_le (h : ∀ x ∈ xs, f x ≤ g x) : mass xs f ≤ mass xs g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x l ih =>
    exact Nat.add_le_add (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

theorem mass_bound (h : ∀ x ∈ xs, f x ≤ b) : mass xs f ≤ xs.length * b :=
  by rw [← mass_const]; exact mass_le h

theorem mass_one [DecidableEq A] (h : xs.Nodup) (a : A) (f : A → Nat) :
    mass xs (fun x => if x = a then f x else 0) = if a ∈ xs then f a else 0 := by
  induction xs with
  | nil => simp
  | cons y l ih =>
    obtain ⟨hy,hl⟩ := List.nodup_cons.mp h
    by_cases he : y = a
    · subst y
      simp [ih hl, hy]
    · simp [he, Ne.symm he, ih hl]

theorem mass_single [DecidableEq A] (h : xs.Nodup) {a : A} (ha : a ∈ xs)
    (hz : ∀ x ∈ xs, x ≠ a → f x = 0) : mass xs f = f a := by
  rw [← ite_eq_left ha (t := f a) (e := 0), ← mass_one h a f]
  apply mass_congr
  intro y hy
  split
  · rfl
  · exact hz y hy ‹_›

theorem mass_relabel {s : A → B} {v : B → Nat}
    (hn : xs.Nodup) (hr : zs.Nodup) (hinj : ∀ x ∈ xs, ∀ y ∈ xs, s x = s y → x = y)
    (hm : ∀ y, y ∈ zs ↔ ∃ x ∈ xs, s x = y) :
    mass xs (fun x => v (s x)) = mass zs v := by
  have hm' : (xs.map s).Nodup :=
    List.pairwise_map.mpr (hn.imp_of_mem fun hx hy hn h => hn (hinj _ hx _ hy h))
  rw [← mass_map]
  apply mass_perm _ _
  exact (List.perm_ext_iff_of_nodup hm' hr).mpr fun y => List.mem_map.trans (hm y).symm

end

section
variable {f g : A → Int} {b : Int}

@[simp] theorem total_nil (f : A → Int) : total [] f = 0 := rfl

@[simp] theorem total_cons (x : A) (l : List A) (f : A → Int) :
    total (x :: l) f = f x + total l f := by simp [total]

@[simp] theorem total_append (l r : List A) (f : A → Int) :
    total (l ++ r) f = total l f + total r f := by simp [total, List.sum_append]

theorem total_congr (h : ∀ x ∈ xs, f x = g x) : total xs f = total xs g := by
  unfold total
  rw [List.map_congr_left h]

theorem total_perm (h : xs.Perm ys) (f : A → Int) : total xs f = total ys f := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y l => simp only [total_cons]; omega
  | trans _ _ i j => exact i.trans j

@[simp] theorem total_map (l : List A) (p : A → B) (f : B → Int) :
    total (l.map p) f = total l (fun x => f (p x)) := by
  simp [total, Function.comp_def]

@[simp] theorem total_flatMap (l : List A) (p : A → List B) (f : B → Int) :
    total (l.flatMap p) f = total l (fun x => total (p x) f) := by
  induction l <;> simp [*]

@[simp] theorem total_cross (l : List A) (r : List B) (f : A × B → Int) :
    total (cross l r) f = total l (fun x => total r (fun y => f (x,y))) := by
  simp [cross]

@[simp] theorem total_zero (l : List A) : total l (fun _ => 0) = 0 := by
  induction l <;> simp [*]

theorem total_vanish (h : ∀ x ∈ xs, f x = 0) : total xs f = 0 :=
  (total_congr (g := fun _ => 0) h).trans (total_zero _)

theorem total_const (l : List A) (v : Int) : total l (fun _ => v) = l.length * v := by
  induction l <;> simp [*, Int.add_mul, Int.add_comm]

theorem total_add (l : List A) (f g : A → Int) :
    total l (fun x => f x + g x) = total l f + total l g := by
  induction l <;> simp [*] <;> omega

theorem total_mul_left (l : List A) (v : Int) (f : A → Int) :
    total l (fun a => v * f a) = v * total l f := by
  induction l <;> simp [*, Int.mul_add]

theorem total_mul_right (l : List A) (f : A → Int) (v : Int) :
    total l (fun a => f a * v) = total l f * v := by
  induction l <;> simp [*, Int.add_mul]

theorem total_swap (l : List A) (r : List B) (h : A → B → Int) :
    total l (fun x => total r (h x)) = total r (fun y => total l (fun x => h x y)) := by
  induction l <;> simp [*, total_add]

theorem total_mul (l : List A) (r : List B) (f : A → Int) (g : B → Int) :
    total l f * total r g = total l (fun x => total r (fun y => f x * g y)) := by
  simp only [total_mul_left, total_mul_right]

theorem total_filter (l : List A) (p : A → Bool) (f : A → Int) :
    total (l.filter p) f = total l (fun a => if p a then f a else 0) := by
  induction l with
  | nil => rfl
  | cons x l ih => cases hx : p x <;> simp [hx, ih]

theorem total_le (h : ∀ x ∈ xs, f x ≤ g x) : total xs f ≤ total xs g := by
  induction xs with
  | nil => exact Int.le_refl _
  | cons x l ih =>
    exact Int.add_le_add (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

theorem total_bound (h : ∀ x ∈ xs, f x ≤ b) : total xs f ≤ xs.length * b :=
  by rw [← total_const]; exact total_le h

theorem total_one [DecidableEq A] (h : xs.Nodup) (a : A) (f : A → Int) :
    total xs (fun x => if x = a then f x else 0) = if a ∈ xs then f a else 0 := by
  induction xs with
  | nil => simp
  | cons y l ih =>
    obtain ⟨hy,hl⟩ := List.nodup_cons.mp h
    by_cases he : y = a
    · subst y
      simp [ih hl, hy]
    · simp [he, Ne.symm he, ih hl]

theorem total_single [DecidableEq A] (h : xs.Nodup) {a : A} (ha : a ∈ xs)
    (hz : ∀ x ∈ xs, x ≠ a → f x = 0) : total xs f = f a := by
  rw [← ite_eq_left ha (t := f a) (e := 0), ← total_one h a f]
  apply total_congr
  intro y hy
  split
  · rfl
  · exact hz y hy ‹_›

theorem total_relabel {s : A → B} {v : B → Int}
    (hn : xs.Nodup) (hr : zs.Nodup) (hinj : ∀ x ∈ xs, ∀ y ∈ xs, s x = s y → x = y)
    (hm : ∀ y, y ∈ zs ↔ ∃ x ∈ xs, s x = y) :
    total xs (fun x => v (s x)) = total zs v := by
  have hm' : (xs.map s).Nodup :=
    List.pairwise_map.mpr (hn.imp_of_mem fun hx hy hn h => hn (hinj _ hx _ hy h))
  rw [← total_map]
  apply total_perm _ _
  exact (List.perm_ext_iff_of_nodup hm' hr).mpr fun y => List.mem_map.trans (hm y).symm

end


theorem total_sub (xs : List A) (f g : A → Int) :
    total xs (fun x => f x - g x) = total xs f - total xs g := by
  induction xs <;> simp [*] <;> omega

theorem total_abs (l : List A) (f : A → Int) :
    (total l f).natAbs ≤ mass l (fun x => (f x).natAbs) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [total_cons, mass_cons]
    exact Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left ih _)

theorem mass_mem_le {a : A} (ha : a ∈ xs) (f : A → Nat) : f a ≤ mass xs f := by
  induction xs with
  | nil => contradiction
  | cons y l ih =>
    rcases List.mem_cons.mp ha with rfl | h
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih h) (Nat.le_add_left _ _)

@[simp] theorem length_cross (l : List A) (r : List B) : (cross l r).length = l.length * r.length := by
  unfold cross
  rw [List.length_flatMap]
  change mass l (fun a => (r.map (fun b => (a,b))).length) = _
  simp only [List.length_map, mass_const]

@[simp] theorem length_draws (xs : List A) (n : Nat) : (draws xs n).length = xs.length ^ n := by
  induction n with
  | zero => simp [draws]
  | succ n ih =>
    rw [draws, List.length_flatMap]
    change mass xs (fun a => ((draws xs n).map (a :: ·)).length) = _
    simp only [List.length_map, ih, mass_const, Nat.pow_succ, Nat.mul_comm]

@[simp] theorem mem_cross {a : A} {b : B} :
    (a,b) ∈ cross xs zs ↔ a ∈ xs ∧ b ∈ zs := by
  simp [cross]

theorem mem_draws {r : Nat} {w : List A} :
    w ∈ draws xs r ↔ w.length = r ∧ ∀ a ∈ w, a ∈ xs := by
  induction r generalizing w with
  | zero => simp [draws]; grind
  | succ n ih =>
    cases w with
    | nil => simp [draws]
    | cons a w => simp [draws, ih]; grind

theorem length_bind (xs : List A) (f : A → List B) :
    (xs.flatMap f).length = mass xs (fun a => (f a).length) := by
  simp [mass]

theorem mass_as_total (xs : List A) (f : A → Nat) :
    (mass xs f : Int) = total xs (fun x => (f x : Int)) := by
  induction xs <;> simp [*]

theorem scatter_apply [DecidableEq A] (l : List (A × Int)) (a : A) :
    scatter l a = total l (fun p => if p.1 = a then p.2 else 0) := by
  unfold scatter group
  change total (l.filter _) Prod.snd = _
  simp [total_filter]

theorem tabulate [DecidableEq A] (h : xs.Nodup) (f : A → Int) (a : A) :
    scatter (xs.map (fun y => (y, f y))) a = if a ∈ xs then f a else 0 := by
  simp [scatter_apply, total_one h a f]

end MSSC
