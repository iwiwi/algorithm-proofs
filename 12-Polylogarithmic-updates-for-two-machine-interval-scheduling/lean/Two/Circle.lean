module

public import Two.Action
public import Two.Bisect

@[expose] public section

namespace Two

def Periodic (P : Int) (A : Int → Prop) : Prop :=
  ∀ p, A p → ∀ d, P ∣ d → A (p+d)

def sent (f : Int → Int) (A : Int → Prop) (y : Int) : Prop :=
  ∃ x, A x ∧ f x = y

/-- Monotone degree-one maps. The right adjoint can move points forward. -/
structure Circle (P : Int) (f : Int → Int) : Prop where
  mono : ∀ {x y}, x ≤ y → f x ≤ f y
  shift : ∀ x d, P ∣ d → f (x+d) = f x + d

variable {P : Int} {f g : Int → Int}

theorem Lift.circle (h : Lift P f) : Circle P f := ⟨@h.mono,h.shift⟩

theorem Circle.id (P : Int) : Circle P (fun x => x) := Lift.id.circle

theorem Circle.cat (a : Circle P f) (b : Circle P g) : Circle P (fun i => g (f i)) where
  mono e := b.mono (a.mono e)
  shift x d hd := by rw [a.shift _ _ hd,b.shift _ _ hd]

theorem Circle.same (a : Circle P f) {x y : Int} (h : x%P = y%P) :
    f x = f y + (x-y) := by
  simpa only [show y + (x-y) = x by omega] using a.shift y (x-y) (div_diff.mpr h)

theorem Circle.congr (a : Circle P f) {x y : Int} (h : x%P = y%P) :
    f x % P = f y % P := by
  rw [a.same h,shift_mod _ (div_diff.mpr h)]

theorem Circle.align (a : Circle P f) {x y : Int} (h : f x % P = y%P) :
    f (x+(y-f x)) = y := by
  rw [a.shift _ _ (div_diff.mpr h.symm)]
  omega

theorem Circle.range (hp : 0 < P) (a : Circle P f) (x : Int) :
    x+f 0-P < f x ∧ f x ≤ x+f 0+P := by
  have hx := Int.emod_nonneg x (show P ≠ 0 by omega)
  have hy := Int.emod_lt_of_pos x hp
  have h := a.mono hx
  have h' := a.mono (Int.le_of_lt hy)
  have z := a.shift 0 P (Int.dvd_refl P)
  rw [Int.zero_add] at z
  have := a.same (Int.emod_emod x P).symm
  omega

theorem Circle.span (hp : 0 < P) (a : Circle P f) {x y : Int} (eq : f x = f y) :
    y-P < x ∧ x < y+P := by
  have hx := a.shift x P (Int.dvd_refl P)
  have hy := a.shift y P (Int.dvd_refl P)
  constructor
  · by_cases h : x+P ≤ y
    · have := a.mono h
      omega
    · omega
  · by_cases h : y+P ≤ x
    · have := a.mono h
      omega
    · omega

/- A finite definition for the specification. The program uses bisection. -/
def boundary (f : Int → Int) (y l : Int) : Nat → Int
  | 0 => l
  | n+1 => if f (l+n+1) ≤ y then l+n+1 else boundary f y l n

theorem boundary_spec (f : Int → Int) (y l : Int) (hl : f l ≤ y) (n : Nat) :
    f (boundary f y l n) ≤ y ∧
    ∀ x, x ≤ l+n → f x ≤ y → x ≤ boundary f y l n := by
  induction n with
  | zero => exact ⟨hl,fun _ le _ => by simp at le; exact le⟩
  | succ n ih =>
    rw [boundary]
    split
    next hy => exact ⟨hy,fun _ le _ => by omega⟩
    next hy =>
      refine ⟨ih.1,fun x h e => ih.2 x ?_ e⟩
      have : x ≠ l+n+1 := fun k => hy (k ▸ e)
      omega

/-- Largest input whose value does not exceed y. -/
def adj (P : Int) (f : Int → Int) (y : Int) : Int :=
  boundary f y (y-f 0-P) (2*P).toNat

theorem adj_le (hp : 0 < P) (a : Circle P f) (x y : Int) :
    x ≤ adj P f y ↔ f x ≤ y := by
  have b := a.range hp (y-f 0-P)
  have h := boundary_spec f y (y-f 0-P) (by omega) (2*P).toNat
  constructor
  · exact fun e => Int.le_trans (a.mono e) h.1
  · intro e
    have := a.range hp x
    exact h.2 x (by omega) e

theorem adj_at (hp : 0 < P) (a : Circle P f) (y : Int) : f (adj P f y) ≤ y :=
  (adj_le hp a _ y).mp (Int.le_refl _)

theorem adj_next (hp : 0 < P) (a : Circle P f) (y : Int) : y < f (adj P f y + 1) := by
  apply Int.lt_of_not_ge
  intro e
  have := (adj_le hp a _ _).mpr e
  omega

theorem Circle.adjoint (hp : 0 < P) (a : Circle P f) : Circle P (adj P f) where
  mono {x y} e := (adj_le hp a _ _).mpr (Int.le_trans (adj_at hp a x) e)
  shift y d hd := by
    have ha : adj P f y+d ≤ adj P f (y+d) := by
      rw [adj_le hp a, a.shift _ _ hd]
      have := adj_at hp a y
      omega
    have hb : adj P f (y+d)-d ≤ adj P f y := by
      rw [adj_le hp a,Int.sub_eq_add_neg,a.shift _ _ (Int.dvd_neg.mpr hd)]
      have := adj_at hp a (y+d)
      omega
    omega

/-- Left endpoint of the input interval at or above y. -/
def lower (P : Int) (f : Int → Int) (y : Int) := adj P f (y-1) + 1

theorem lower_le (hp : 0 < P) (a : Circle P f) (x y : Int) :
    lower P f y ≤ x ↔ y ≤ f x := by
  have := adj_le hp a x (y-1)
  unfold lower
  omega

theorem lower_at (hp : 0 < P) (a : Circle P f) (y : Int) : y ≤ f (lower P f y) :=
  (lower_le hp a _ _).mp (Int.le_refl _)

def RaisesOnly (P w : Int) (f g : Int → Int) : Prop :=
  ∀ x, f x ≤ g x ∧ (f x = g x ∨ f x % P = w%P)

/-- Removing one ray can change an adjoint only on one old output. -/
theorem adj_change {w : Int} (hp : 0 < P) (a : Circle P f) (b : Circle P g)
    (r : RaisesOnly P w f g) (y : Int) :
    adj P g y ≤ adj P f y ∧
    (adj P f y = adj P g y ∨ adj P f y % P = adj P f w % P) := by
  have hy := adj_at hp a y
  refine ⟨(adj_le hp a _ y).mpr (Int.le_trans (r _).1 (adj_at hp b y)),?_⟩
  by_cases t : g (adj P f y) ≤ y
  · exact .inl (Int.le_antisymm ((adj_le hp b _ _).mpr t)
      ((adj_le hp a _ _).mpr (Int.le_trans (r _).1 (adj_at hp b y))))
  · have z := (r (adj P f y)).2.resolve_left (fun e => t (e ▸ hy))
    have e : adj P f (f (adj P f y)) = adj P f y :=
      Int.le_antisymm ((a.adjoint hp).mono hy) ((adj_le hp a _ _).mpr (Int.le_refl _))
    exact .inr (e ▸ (a.adjoint hp).congr z)

namespace Machine

variable {δ : Nat} {I : Type} {D : Context I} {p : I → Int} {u : I → Int → Int}

def Query.adjoint (wp : Word δ D p) (hp : ∀ i, 0 < p i) (c : ∀ i, Circle (p i) (u i))
    (q : Query δ D u) : Query (δ+1) D (fun i => adj (p i) (u i)) := by
  intro J E f path y arg
  apply arg.bind (Nat.le_succ δ)
  intro wy
  have e : Access (E.plus (fun j => Cell.num (y j))) D f := path.comp (Access.plus E _)
  have wz := wy.sub (q e (Word.int _ 0))
  apply bisect (wz.sub (wp.atCtx e)) (wz.add (wp.atCtx e))
  · intro j
    have h := hp (f j)
    have a := c (f j)
    have := a.range h (adj (p (f j)) (u (f j)) (y j))
    have := adj_at h a (y j)
    have := adj_next h a (y j)
    have := a.range h (adj (p (f j)) (u (f j)) (y j)+1)
    dsimp only
    omega
  · intro K F g b x wx _
    refine ((wy.atCtx b).lt (q (e.comp b) (wx.add (Word.int _ 1)))).iff ?_
    intro i
    have := adj_le (hp (f (g i))) (c (f (g i))) (x i + 1) (y (g i))
    dsimp only
    omega

def Query.lower (wp : Word δ D p) (hp : ∀ i, 0 < p i) (c : ∀ i, Circle (p i) (u i))
    (q : Query δ D u) : Query (δ+1) D (fun i => Two.lower (p i) (u i)) :=
  fun e _ w => ((q.adjoint wp hp c) e (w.sub (Word.int _ 1))).add (Word.int _ 1)

end Machine
end Two
