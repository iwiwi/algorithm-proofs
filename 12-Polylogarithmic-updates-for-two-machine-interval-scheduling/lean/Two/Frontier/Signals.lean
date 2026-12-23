module
public import Two.Frontier.Beacon

@[expose] public section
namespace Two
open Duo Keys

/-- Merge a local request with the product supplied by the children. -/
def effect (P : Int) (a : Duo) (u : Int → Int) (k : Keys) (p : Signal) (x : Int) :=
  let y := clamp P a.f p x
  max (u y) (mode P a k y)

def active (b : Bool) (p : Signal) := if b then p else none

variable {P : Int} {a : Duo} {s t : List Job} {u : Int → Int} {f g : Int → Int}
  {b : Bool} {p : Signal}

theorem not_sync_deriv (hp : 0 < P) (v : Valid s) (n : ¬synced P (first P s)) :
    capped P s = diag P s := by
  apply funext
  intro x
  have a : ∃ y, first P s x % P ≠ first P s y % P := by
    apply Classical.byContradiction
    intro r
    have h (y : Int) : first P s x % P = first P s y % P :=
      Decidable.byContradiction (fun e => r ⟨y,e⟩)
    exact n ((synced_iff hp (first_lift hp v).circle).mpr
      fun y z => (h y).symm.trans (h z))
  obtain ⟨_,h⟩ := a
  exact capped_exact hp v h

theorem effect_none (h : ∀ x, a.f x ≤ u x) (P : Int) :
    effect P a u .empty none = u := by
  funext x
  change max (u x) (mode P a .empty x) = u x
  simp [mode,Supports,Int.max_eq_left (h x)]

theorem effect_first (hp : 0 < P) (v : Valid s) (e : capped P s = diag P s)
    (p : Signal) : effect P (ofJobs P s) (first P s) (pulse P (first P s) p) p =
      intended P s p := by
  cases p with
  | none => exact effect_none (a:=ofJobs P s) (fun _ => Int.le_refl _) _
  | some p =>
    funext x
    have c := (first_lift hp v).circle
    let y := clamp P (first P s) (some p) x
    have k : first P s y = first P s x := clamp_keep hp c _ _
    have b : first P s (clamp P (first P s) (some p) x) ≤ diag P s (clamp P (first P s) (some p) x) := first_le hp v y y
    simp only [effect,ofJobs,pulse,mode,Supports,mem_one,e,intended]
    by_cases h : first P s p%P = first P s x%P
    · rw [ite_eq_left (by rw [k];exact h.symm),Int.max_eq_right b,
        periodic_meet hp v h,clamp_same hp c h]
    · rw [ite_eq_right (by rw [k];exact Ne.symm h),Int.max_self,k,separate hp v h]

theorem effect_sync (hp : 0 < P) (v : Valid s) (z : synced P (first P s))
    (p : Int) : effect P (ofJobs P s) (diag P s) (pulse P (first P s) (some p)) (some p) =
      second P s p := by
  funext x
  have c := (first_lift hp v).circle
  have e := (synced_iff hp c).mp z p x
  let y := clamp P (first P s) (some p) x
  have le : mode P (ofJobs P s) (pulse P (first P s) (some p)) y ≤ diag P s y :=
    Int.le_trans ((jobs_ok hp v).mode_le _).2 (Int.min_le_right ..)
  change max (diag P s y) (mode P (ofJobs P s) (pulse P (first P s) (some p)) y) = _
  rw [Int.max_eq_left le,periodic_meet hp v e]
  exact congrArg _ (clamp_same hp c e)

theorem admissible_children (hp : 0 < P) (c : Circle P f) (d : Circle P g)
    (e : admissible P (fun x => g (f x)) p) (b : Bool) :
    let q := chooseSignal P (fun x => g (f x)) b p
    admissible P f q ∧ admissible P g (pass q f) := by
  dsimp only [chooseSignal]
  by_cases h : synced P (fun x => g (f x))
  · have := e h
    cases p <;> cases b <;> simp_all [pass,admissible]
  · have a := sync_factors hp c d h
    exact ⟨fun k => False.elim (a.1 k),fun k => False.elim (a.2 k)⟩

theorem effect_step (hp : 0 < P) (v : Valid s) (a : admissible P (first P s) p) (b : Bool) :
    let q := chooseSignal P (first P s) b p
    let z := active b p
    effect P (ofJobs P s) (intended P s q) (pulse P (first P s) z) z =
      intended P s p := by
  cases b with
  | false =>
    apply effect_none (a:=ofJobs P s)
    cases p with
    | none => exact fun _ => Int.le_refl _
    | some p => exact first_le hp v p
  | true =>
    simp only [chooseSignal,active,ite_true]
    split
    next h =>
      have e : intended P s (some (tip P (first P s) 0)) = diag P s :=
        funext (beacon_diag hp v h)
      rw [e]
      cases p with
      | none => exact False.elim (a h rfl)
      | some p => exact effect_sync hp v h _
    next h => exact effect_first hp v (not_sync_deriv hp v h) _

theorem effect_leaf (hp : 0 < P) (v : Valid s) (l : s.length ≤ 1) (p : Signal) :
    effect P (ofJobs P s) (first P s) (pulse P (first P s) p) p = intended P s p := by
  apply effect_first hp v
  cases s with
  | nil => exact funext (capped_empty hp)
  | cons j s =>
    have q : s = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at l; omega)
    subst s
    apply funext
    intro x
    have h := (valid_cons v).1
    have z := gate_turn_up hp (by omega : (j.l : Int)-P < j.r-P) x
    change min (gate P (j.r-P) j.l x+P) (diag P [j] x) = diag P [j] x
    exact Int.min_eq_right (Int.le_trans ((diag_lift hp v).down _) (Int.le_of_lt z))

end Two
