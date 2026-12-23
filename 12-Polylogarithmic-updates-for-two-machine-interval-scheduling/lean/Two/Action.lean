module

public import Two.Lift

@[expose] public section

namespace Two

/-! Pair action of a block. Lists are in reverse execution order. -/

def Job.single (j : Job) (P : Int) := gate P (j.r-P) j.l
def Job.second (j : Job) (P : Int) := spare P (j.r-P) j.l

def first (P : Int) : List Job → Int → Int
  | [], x => x
  | j::s, x => j.single P (first P s x)

def second (P : Int) : List Job → Int → Int → Int
  | [], _, x => x
  | j::s, p, x => j.second P (first P s p) (second P s p x)

/-- Double input, with the first trajectory removed from the output. -/
def diag (P : Int) (s : List Job) (x : Int) := second P s x x

variable {P : Int} {s : List Job}

theorem valid_cons {j : Job} (h : Valid (j::s)) : j.l < j.r ∧ Valid s :=
  ⟨h j (by simp), fun i hi => h i (by simp [hi])⟩

theorem single_lift {j : Job} (h : 0 < P) (hj : j.l < j.r) :
    Lift P (j.single P) := lift_gate h (by omega)

theorem second_lift (h : 0 < P) (s : List Job) (p : Int) :
    Lift P (second P s p) := by
  induction s with
  | nil => exact Lift.id
  | cons j s ih => exact ih.trans (lift_spare h _)

theorem first_lift (h : 0 < P) (v : Valid s) : Lift P (first P s) := by
  induction s with
  | nil => exact Lift.id
  | cons j s ih =>
    have w := valid_cons v
    exact (ih w.2).trans (single_lift h w.1)

theorem first_le (h : 0 < P) (v : Valid s) (p x : Int) :
    first P s x ≤ second P s p x := by
  induction s with
  | nil => exact Int.le_refl _
  | cons j s ih =>
    have w := valid_cons v
    exact Int.le_trans ((single_lift h w.1).mono (ih w.2)) (gate_le_spare ..)

theorem first_cat (P : Int) (s t : List Job) (x : Int) :
    first P (t++s) x = first P t (first P s x) := by
  induction t with
  | nil => rfl
  | cons j t ih => simp only [List.cons_append, first, ih]

theorem second_cat (P : Int) (s t : List Job) (p x : Int) :
    second P (t++s) p x = second P t (first P s p) (second P s p x) := by
  induction t with
  | nil => rfl
  | cons j t ih => simp only [List.cons_append, second, ih, first_cat]

theorem second_congr (h : 0 < P) (v : Valid s) {p q : Int}
    (eq : p%P = q%P) (x : Int) : second P s p x = second P s q x := by
  induction s with
  | nil => rfl
  | cons j s ih =>
    have hv := (valid_cons v).2
    simp only [second, ih hv, Job.second, spare_same _ _ ((first_lift h hv).congr eq)]

theorem separate (h : 0 < P) (v : Valid s) {p x : Int}
    (hne : first P s p % P ≠ first P s x % P) :
    second P s p x = first P s x := by
  induction s with
  | nil => rfl
  | cons j s ih =>
    have w := valid_cons v
    have ne : first P s p % P ≠ first P s x % P :=
      fun e => hne ((single_lift h w.1).congr e)
    rw [second, ih w.2 ne]
    exact spare_sep hne

/-- At the first merger both choices agree with the double start at the
lower input. The old diagonal residual lies between the incoming values. -/
theorem meet (h : 0 < P) (v : Valid s) {x p : Int} (le : x ≤ p)
    (eq : first P s x = first P s p) :
    second P s p x = diag P s x ∧ second P s x p = diag P s x := by
  induction s with
  | nil =>
    change x = p at eq
    subst p
    exact ⟨rfl,rfl⟩
  | cons j s ih =>
    have w := valid_cons v
    have f := first_lift h w.2
    by_cases e : first P s x = first P s p
    · obtain ⟨u,t⟩ := ih w.2 e
      unfold diag at *
      simp only [second,u,t,e, and_self]
    · have ne : first P s x % P ≠ first P s p % P := by
        intro he
        have a := (single_lift h w.1).same he
        rw [first,first] at eq
        omega
      have sm := separate h w.2 ne
      have rg := (second_lift h s x).mono le
      rw [sm] at rg
      have l : first P s x < first P s p := by have := f.mono le; omega
      have m := spare_merge (a:=j.r-P) (b:=j.l) h (by omega)
        l eq (first_le h w.2 x x) rg
      have n := spare_merge (a:=j.r-P) (b:=j.l) h (by omega)
        l eq (f.mono le) (Int.le_refl _)
      unfold diag
      simp only [second, separate h w.2 ne.symm, sm, Job.second,m.1,m.2,n.2, and_self]

theorem meet_min (h : 0 < P) (v : Valid s) {p x : Int}
    (e : first P s p = first P s x) :
    second P s p x = diag P s (min p x) := by
  rcases Int.le_total p x with l|l
  · rw [Int.min_eq_left l]
    exact (meet h v l e).2
  · rw [Int.min_eq_right l]
    exact (meet h v l e.symm).1

theorem periodic_meet (h : 0 < P) (v : Valid s) {p x : Int}
    (e : first P s p % P = first P s x % P) :
    second P s p x = diag P s (min (p+(first P s x-first P s p)) x) := by
  have hd := div_diff.mpr e.symm
  rw [second_congr h v (shift_mod p hd).symm]
  apply meet_min h v
  rw [(first_lift h v).shift _ _ hd]
  omega

theorem diag_interlace (h : 0 < P) (v : Valid s) {x y : Int} (le : x ≤ y)
    (hne : first P s x % P ≠ first P s y % P) :
    diag P s x ≤ first P s y := by
  have t := (second_lift h s x).mono le
  rw [separate h v hne] at t
  exact t

theorem diag_shift (h : 0 < P) (v : Valid s) (x d : Int) (hd : P ∣ d) :
    diag P s (x+d) = diag P s x + d := by
  unfold diag
  rw [second_congr h v (shift_mod x hd), (second_lift h s x).shift _ _ hd]

theorem diag_lift (h : 0 < P) (v : Valid s) : Lift P (diag P s) where
  shift := diag_shift h v
  down x := (second_lift h s x).down x
  mono {x y} le := by
    by_cases d : first P s x % P = first P s y % P
    · let k := first P s y - first P s x
      have hd : P ∣ k := div_diff.mpr d.symm
      have hk : 0 ≤ k := Int.sub_nonneg_of_le ((first_lift h v).mono le)
      have ey : first P s (x+k) = first P s y := by
        rw [(first_lift h v).shift _ _ hd]
        unfold k
        omega
      rcases Int.le_total (x+k) y with f|f
      · have m := (second_lift h s y).mono f
        rw [(meet h v f ey).1, diag_shift h v x k hd] at m
        exact Int.le_trans (show diag P s x ≤ diag P s x + k by omega) m
      · have m := (second_lift h s x).mono le
        rw [second_congr h v (shift_mod x hd).symm y, (meet h v f ey.symm).1] at m
        exact m
    · exact Int.le_trans (diag_interlace h v le d) (first_le h v y y)

end Two
