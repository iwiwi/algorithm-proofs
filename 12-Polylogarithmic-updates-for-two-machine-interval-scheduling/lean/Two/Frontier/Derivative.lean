module
public import Two.Select

@[expose] public section
namespace Two

variable {P a b p x : Int} {s t : List Job} {j : Job}

theorem gate_turn_up (h : 0 < P) (l : b-P < a) (x : Int) :
    x < gate P a b x + P := by
  have := turn_bounds h b x
  unfold gate off
  omega

theorem spare_diag_clip (h : 0 < P) (l : b-P < a) (r : p ≤ x) :
    min (gate P a b p + P) (spare P a b p x) =
      max p (gate P a b (min (p+P) x)) := by
  have f := lift_gate h l
  have fst := f.shift p P (Int.dvd_refl _)
  have t := gate_turn_up h l p
  have d := f.mono (show min (p+P) x ≤ p+P by omega)
  by_cases c : p+P ≤ x
  · have l1 := f.mono c
    have l2 := gate_le_spare P a b p x
    rw [Int.min_eq_left c]; omega
  rw [Int.min_eq_right (by omega : x ≤ p+P)]
  have u := turn_bounds h b p
  have v := turn_bounds h b x
  clear d fst
  by_cases m : turn P b p ≤ a
  · unfold spare
    rw [Int.max_eq_left m]
    have hi := f.mono (show x ≤ p+P by omega)
    rw [f.shift _ _ (Int.dvd_refl _)] at hi
    have lo := f.mono r
    rw [gate_idle m] at lo
    omega
  unfold spare
  rw [Int.max_eq_right (by omega : a ≤ turn P b p)]
  have low := gate_hit (b:=b) (P:=P) (x:=p) (a:=a) (by omega)
  rw [low]
  rcases off_order h b r with e|e
  · have k : turn P b p ≤ turn P b x := by unfold off at e; omega
    rw [gate_hit k,gate_hit (a:=a) (b:=b) (x:=x) (by omega)]
    unfold off at *
    omega
  · have t : turn P b x ≤ turn P b p := by unfold off at e; omega
    have o : off P b x = off P b p + P := by
      have h₁ := off_dvd P b x
      have h₂ := off_dvd P b p
      by_cases q : off P b x = off P b p + P
      · exact q
      have := Int.le_of_dvd (by omega) (Int.dvd_sub h₁ (Int.dvd_add h₂ (Int.dvd_refl P)))
      unfold off at *; omega
    rw [gate_idle t]
    have gx : gate P a b x = min x (a + off P b p + P) := by
      unfold gate
      unfold off at *
      omega
    rw [gx]
    unfold off at *
    omega

/-- The diagonal truncated to one extra turn. -/
def capped (P : Int) (s : List Job) (x : Int) :=
  min (first P s x+P) (diag P s x)

theorem capped_cons (h : 0 < P) (v : Valid (j::s)) (x : Int) :
    capped P (j::s) x = max (first P s x) (j.single P (capped P s x)) := by
  have k := valid_cons v
  exact spare_diag_clip h (by have := k.1; omega : (j.l : Int)-P < j.r-P)
    (first_le h k.2 x x)

theorem capped_empty (h : 0 < P) (x : Int) : capped P [] x = x := by
  simp only [capped,diag,first,second]; omega

theorem capped_ge (h : 0 < P) (v : Valid s) (x : Int) : first P s x ≤ capped P s x := by
  have := first_le h v x x
  unfold capped diag; omega

theorem capped_interlace (h : 0 < P) (v : Valid s) {x y : Int}
    (lt : first P s x < first P s y) : capped P s x ≤ first P s y := by
  by_cases e : first P s x % P = first P s y % P
  · have := Int.le_of_dvd (by omega) (div_diff.mpr e.symm)
    unfold capped; omega
  have le : x ≤ y := by
    by_cases l : y ≤ x
    · have := (first_lift h v).mono l; omega
    omega
  have := diag_interlace h v le e
  unfold capped; omega

theorem capped_cat (h : 0 < P) (v : Valid (t++s)) (x : Int) :
    capped P (t++s) x = max (first P t (capped P s x))
      (capped P t (first P s x)) := by
  induction t with
  | nil => rw [List.nil_append,capped_empty h]; exact (Int.max_eq_left (capped_ge h v x)).symm
  | cons j t ih =>
    rw [List.cons_append] at v ⊢
    have k := valid_cons v
    have e : Valid (j::t) := fun a m => v a (by
      rcases m with _|⟨_,m⟩
      · exact .head _
      · exact .tail _ (List.mem_append_left _ m))
    rw [capped_cons h v,capped_cons h e,first_cat,ih k.2,first]
    have lift := single_lift (j:=j) h k.1
    rcases Int.le_total (first P t (capped P s x)) (capped P t (first P s x)) with le|le
    · rw [Int.max_eq_right le]; have := lift.mono le; omega
    · rw [Int.max_eq_left le]; have := lift.mono le; omega
end Two
namespace Two

inductive Fault : List Job → List Job → Prop where
  | same : Fault s s
  | skip : Fault (j::s) s
  | keep : Fault s t → Fault (j::s) (j::t)

variable {P x : Int} {s t : List Job} {j : Job}

theorem capped_greatest (h : 0 < P) (v : Valid s) (x : Int) :
    (∃ t, Fault s t ∧ capped P s x = first P t x) ∧
    ∀ t, Fault s t → first P t x ≤ capped P s x := by
  induction s with
  | nil =>
    rw [capped_empty h]
    exact ⟨⟨[],.same,rfl⟩,fun _ e => by cases e; exact Int.le_refl _⟩
  | cons j s ih =>
    have k := valid_cons v
    have q := single_lift (j:=j) h k.1
    obtain ⟨⟨t,r,u⟩,z⟩ := ih k.2
    rw [capped_cons h v]
    constructor
    · rcases Int.le_total (first P s x) (j.single P (capped P s x)) with e|e
      · exact ⟨j::t,.keep r,by rw [Int.max_eq_right e,u,first]⟩
      · exact ⟨s,.skip,Int.max_eq_left e⟩
    · intro l f
      cases f with
      | same => exact Int.le_trans (q.down _) (Int.le_max_left ..)
      | skip => exact Int.le_max_left ..
      | keep m => exact Int.le_trans (q.mono (z _ m)) (Int.le_max_right ..)

/-- Distinct first terminals guarantee no loss on truncation. -/
theorem capped_exact (h : 0 < P) (v : Valid s) {x y : Int}
    (e : first P s x%P ≠ first P s y%P) :
    capped P s x = diag P s x := by
  let z := turn P (x+P) y
  have l : x ≤ z := by have := turn_bounds h (x+P) y; dsimp [z]; omega
  have b := (first_lift h v).mono (show z ≤ x+P from (turn_bounds h (x+P) y).2)
  rw [(first_lift h v).shift _ _ (Int.dvd_refl _)] at b
  have q := (first_lift h v).congr (turn_mod P (x+P) y)
  have := diag_interlace h v l (fun k => e (k.trans q))
  exact Int.min_eq_right (by omega)

/-- A single erasure interlaces the two capped profiles. -/
theorem capped_sandwich (h : 0 < P) (v : Valid s) (w : Fault s t) (x : Int) :
    first P s x ≤ first P t x ∧ first P t x ≤ capped P s x ∧
    capped P s x ≤ capped P t x := by
  induction w with
  | same => exact ⟨Int.le_refl _,capped_ge h v x,Int.le_refl _⟩
  | @skip j s =>
    have k := valid_cons v
    have a := single_lift (j:=j) h k.1
    rw [capped_cons h v,first]
    have := a.down (capped P s x)
    have := capped_ge h k.2 x
    exact ⟨a.down _,Int.le_max_left ..,by omega⟩
  | @keep s t j f ih =>
    have k := valid_cons v
    have r : Valid t := by
      have z : t.Sublist s := by
        clear k v ih
        induction f with
        | same => exact List.Sublist.refl _
        | skip => exact .cons _ (List.Sublist.refl _)
        | keep _ r => exact .cons_cons _ r
      exact fun i m => k.2 i (z.subset m)
    have v' : Valid (j::t) := by
      intro i m
      rcases List.mem_cons.mp m with a|a
      · subst i; exact k.1
      · exact r i a
    have a := single_lift (j:=j) h k.1
    obtain ⟨r1,r2,r3⟩ := ih k.2
    rw [capped_cons h v,capped_cons h v',first,first]
    have := a.mono r2
    have := a.mono r3
    exact ⟨a.mono r1,by omega⟩

end Two
