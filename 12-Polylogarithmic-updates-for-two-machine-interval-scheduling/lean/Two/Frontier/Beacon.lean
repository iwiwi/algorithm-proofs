module
public import Two.Frontier.BothCross

@[expose] public section

namespace Two

/-- A synchronized action has one terminal residue on the circle. -/
def synced (P : Int) (f : Int → Int) :=
  nextOut P f (f 0) % P = f 0 % P

instance (P : Int) (f : Int → Int) : Decidable (synced P f) :=
  inferInstanceAs (Decidable (_ % P = f 0 % P))

/-- A mark at a node comes from its closest designated ancestor. -/
abbrev Signal := Option Int

def pass (p : Signal) (f : Int → Int) := p.map f

def chooseSignal (P : Int) (f : Int → Int) (b : Bool) (p : Signal) :=
  if b then (if synced P f then some (tip P f 0) else none) else p

def pulse (P : Int) (f : Int → Int) : Signal → Keys
  | none => .empty
  | some p => .one (f p%P)

def clamp (P : Int) (f : Int → Int) : Signal → Int → Int
  | none => id
  | some p => gate P p (tip P f p)

def intended (P : Int) (s : List Job) : Signal → Int → Int
  | none => first P s
  | some p => second P s p

def admissible (P : Int) (f : Int → Int) (p : Signal) := synced P f → p ≠ none

variable {P x p y : Int} {f g : Int → Int} {s t : List Job}

theorem synced_iff (hp : 0 < P) (c : Circle P f) :
    synced P f ↔ ∀ x y, f x % P = f y % P :=
  ⟨fun e x y => (next_same hp c 0 e x).trans (next_same hp c 0 e y).symm,
    fun e => e _ _⟩

theorem sync_factors (hp : 0 < P) (a : Circle P f) (b : Circle P g)
    (h : ¬synced P (fun x => g (f x))) : ¬synced P f ∧ ¬synced P g :=
  ⟨fun v => h ((synced_iff hp (a.cat b)).mpr (fun x y =>
     b.congr ((synced_iff hp a).mp v x y))),
    fun v => h ((synced_iff hp (a.cat b)).mpr (fun _ _ => (synced_iff hp b).mp v _ _))⟩

theorem clamp_low (hp : 0 < P) (c : Circle P f) (p : Int) :
    tip P f p - P < p := by
  have := c.span hp (tip_eq hp c p)
  omega

theorem clamp_lift (hp : 0 < P) (c : Circle P f) (m : Signal) :
    Lift P (clamp P f m) := by
  cases m with
  | none => exact .id
  | some p => exact lift_gate hp (clamp_low hp c p)

theorem clamp_same (hp : 0 < P) (c : Circle P f) (a : f p % P = f x % P) :
    clamp P f (some p) x = min (p+(f x-f p)) x := by
  let d := f x-f p
  have k := div_diff.mpr a.symm
  have eq : f (x+ -d) = f p := by rw [c.shift _ _ (Int.dvd_neg.mpr k)]; omega
  have h : x+ -d ≤ tip P f p := (adj_le hp c ..).mpr (Int.le_of_eq eq)
  have t := c.span hp (eq.trans (tip_eq hp c p).symm)
  have e : turn P (tip P f p) x = x+ -d := by
    rw [turn_same _ (shift_mod x (Int.dvd_neg.mpr k)).symm,turn_eq (by omega) h]
  rw [clamp,gate,off]
  rw [e]
  unfold d at *
  omega

theorem clamp_other (hp : 0 < P) (c : Circle P f) (a : f p % P ≠ f x % P) :
    clamp P f (some p) x = x := by
  apply gate_idle
  by_cases q : turn P (tip P f p) x ≤ p
  · exact q
  have lo := c.mono (show p ≤ turn P (tip P f p) x by omega)
  have hi := c.mono (turn_bounds hp (tip P f p) x).2
  rw [tip_eq hp c] at hi
  exact False.elim (a ((congrArg (·%P) (Int.le_antisymm lo hi)).trans
    (c.congr (turn_mod ..))))

theorem clamp_keep (hp : 0 < P) (c : Circle P f) (m : Signal) (x : Int) :
    f (clamp P f m x) = f x := by
  cases m with
  | none => rfl
  | some p =>
    by_cases a : f p % P = f x % P
    · rw [clamp_same hp c a]
      rcases Int.le_total (p+(f x-f p)) x with k|k
      · rw [Int.min_eq_left k,c.align a]
      · rw [Int.min_eq_right k]
    · rw [clamp_other hp c a]

theorem beacon_diag (hp : 0 < P) (v : Valid s)
    (z : synced P (first P s)) (x : Int) :
    second P s (tip P (first P s) 0) x = diag P s x := by
  have c := (first_lift hp v).circle
  have e := (synced_iff hp c).mp z (tip P (first P s) 0) x
  rw [periodic_meet hp v e]
  have h := tip_above hp c x
  rw [tip_eq hp c] at *
  have t : tip P (first P s) x = tip P (first P s) 0 +
      (first P s x - first P s 0) := (c.adjoint hp).same e.symm
  rw [Int.min_eq_right (by omega)]

theorem intended_cat (P : Int) (s t : List Job) (m : Signal) :
    intended P (t++s) m = fun x => intended P t (pass m (first P s)) (intended P s m x) := by
  cases m with
  | none => exact funext (fun _ => first_cat ..)
  | some p => exact funext (fun _ => second_cat ..)

end Two
