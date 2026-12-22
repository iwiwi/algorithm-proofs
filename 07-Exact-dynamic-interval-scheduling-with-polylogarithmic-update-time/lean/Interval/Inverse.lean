module

public import Interval.Sample

@[expose] public section

/-!
First true point of a monotone predicate. An inverse is needed only on a
bracket with opposite answers at its ends. This convention lets us lift an
inverse through a composition, using one search in each child, even if the
left map has gaps or constant stretches.
-/
namespace Interval.Fast

open Page (mid)

def Beyond (k z : Nat) (o : Out) : Prop :=
  o.count < k ∨ (o.count = k ∧ z ≤ o.last)

instance (k z : Nat) (o : Out) : Decidable (Beyond k z o) := by
  unfold Beyond
  infer_instance

def Grid.seek (t : Grid) (k z : Nat) : Nat → Nat → Nat → Nat
  | 0, a, _ => a
  | d+1, a, b =>
    if a < b then
      let m := mid a b
      if Beyond k z (t.left.edge.getD ⟨0,m⟩) then t.left.seek k z d a m
      else t.right.seek k z d (m+1) b
    else a

variable {a b d x B C k z : Nat} {t : Grid} {f : Transition}

theorem seek_ge (t : Grid) (k z d a b : Nat) : a ≤ t.seek k z d a b := by
  induction d generalizing t a b with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    rw [Grid.seek]
    split
    next ab =>
      have h := Page.halves ab
      dsimp only
      split
      · exact ih _ _ _
      · exact Nat.le_trans (show a ≤ mid a b+1 by omega) (ih _ _ _)
    · exact Nat.le_refl _

theorem seek_spec (st : t.shape d a b) (ab : a ≤ b) (size : b < a+2^d)
    (values : ∀ x, a ≤ x → x ≤ b → (t.look d a b x).getD ⟨0,x⟩ = f x)
    (mono : ∀ x y, a ≤ x → x ≤ y → y ≤ b → Beyond k z (f x) → Beyond k z (f y))
    (top : Beyond k z (f b)) :
    ∀ x, a ≤ x → x ≤ b → (t.seek k z d a b ≤ x ↔ Beyond k z (f x)) := by
  induction d generalizing t a b with
  | zero =>
    intro x ax xb
    have eq : x = b := by simp at size; omega
    subst x
    exact iff_of_true ab top
  | succ d ih =>
    intro x ax xb
    rw [Grid.seek]
    split
    next lt =>
      have hm := Page.halves lt
      have sz := Page.half_size size
      have vl : ∀ y, a ≤ y → y ≤ mid a b → (t.left.look d a (mid a b) y).getD
          ⟨0,y⟩ = f y := by
        intro y ay ym
        simpa only [Grid.look, ite_eq_left ym] using values y ay (by omega)
      have vr : ∀ y, mid a b+1 ≤ y → y ≤ b → (t.right.look d (mid a b+1) b y).getD
          ⟨0,y⟩ = f y := by
        intro y my yb
        simpa only [Grid.look, ite_eq_right (show ¬y ≤ mid a b by omega)]
          using values y (by omega) yb
      dsimp only
      rw [Grid.edge_eq st.2.2.2.1 hm.1, vl _ hm.1 (Nat.le_refl _)]
      split
      next yes =>
        have l := ih st.2.2.2.1 hm.1 sz.1 vl
          (fun u v h i j => mono u v h i (by omega)) yes
        by_cases xm : x ≤ mid a b
        · exact l x ax xm
        · exact iff_of_true (Nat.le_trans ((l _ hm.1 (Nat.le_refl _)).mpr yes) (by omega))
            (mono _ _ hm.1 (by omega) xb yes)
      next no =>
        by_cases xm : x ≤ mid a b
        · have low := seek_ge t.right k z d (mid a b+1) b
          exact iff_of_false (by omega)
            (fun win => no (mono _ _ ax xm (Nat.le_of_lt hm.2) win))
        exact ih st.2.2.2.2 hm.2 sz.2 vr
          (fun u v h i j => mono u v (by omega) i j) top x (by omega) xb
    next small =>
      have eq : x = b := by omega
      subst x
      exact iff_of_true ab top

abbrev Search := Nat → Nat → Nat

def Inverse (f : Transition) (a b : Nat) (find : Search) : Prop :=
  ∀ k z, ¬ Beyond k z (f a) → Beyond k z (f b) →
    ∀ x, a ≤ x → x ≤ b → (find k z ≤ x ↔ Beyond k z (f x))

def Grid.first (t : Grid) (d B : Nat) : Search := fun k z => t.seek k z d 0 B

theorem inverse_grid (fit : t.FitsGrid d B f) (w : B < 2^d) (reg : Regular f B)
    (a : Nat) (bb : b ≤ B) : Inverse f a b (t.first d B) := by
  intro k z _ yes x _ xb
  have mono : ∀ x y, 0 ≤ x → x ≤ y → y ≤ B → Beyond k z (f x) → Beyond k z (f y) := by
    intro u v _ uv vb
    have := reg uv vb
    unfold Band at this
    unfold Beyond
    omega
  exact seek_spec fit.1 (Nat.zero_le _) (by simpa using w)
    (fun u _ ub => fit.2 u ub) mono (mono b B (Nat.zero_le _) bb (Nat.le_refl _) yes)
    x (Nat.zero_le _) (Nat.le_trans xb bb)

/-- On a fixed count span of the left child, first find the threshold
in the right input domain, then find its first preimage in the left. -/
def liftSearch (left right : Search) (c : Nat) : Search :=
  fun k z => left c (right (k-c) z)

theorem inverse_lift {l r : Pool} {il ir : Search} (ab : a ≤ b) (bb : b ≤ B)
    (rl : Regular (scan l) B) (lc : (scan l a).count = (scan l b).count)
    (sl : Inverse (scan l) a b il)
    (sr : Inverse (scan r) (scan l a).last (scan l b).last ir) :
    Inverse (scan (l ++ r)) a b (liftSearch il ir (scan l a).count) := by
  intro k z before after
  have cap : (scan l a).count ≤ k := by
    simp only [Beyond, scan_append, Out.add] at after
    omega
  have same (x : Nat) (ax : a ≤ x) (xb : x ≤ b) :
      Beyond k z (scan (l ++ r) x) ↔
      Beyond (k-(scan l a).count) z (scan r (scan l x).last) := by
    have e := (rl.between ab bb lc ax xb).1
    simp only [Beyond, scan_append, Out.add]
    omega
  rw [same a (Nat.le_refl _) ab] at before
  rw [same b ab (Nat.le_refl _)] at after
  have right := sr _ _ before after
  have leftEq (x : Nat) (ax : a ≤ x) (xb : x ≤ b) :
      Beyond (scan l a).count (ir (k-(scan l a).count) z) (scan l x) ↔
      Beyond (k-(scan l a).count) z (scan r (scan l x).last) := by
    obtain ⟨e, lo, hi⟩ := rl.between ab bb lc ax xb
    rw [← right _ lo hi]
    unfold Beyond
    omega
  exact fun x ax xb => (sl _ _ (fun h => before ((leftEq a (Nat.le_refl _) ab).mp h))
    ((leftEq b ab (Nat.le_refl _)).mpr after) x ax xb).trans
    ((leftEq x ax xb).trans (same x ax xb).symm)

variable {find : Search}

theorem Inverse.edge (inv : Inverse f a b find) (ab : a ≤ b)
    (no : ¬Beyond k z (f a)) (yes : Beyond k z (f b)) :
    let x := find k z - 1
    a ≤ x ∧ x < b ∧ ¬Beyond k z (f x) ∧ Beyond k z (f (x+1)) := by
  have bracket := inv _ _ no yes
  have low : ¬find k z ≤ a := fun h => no ((bracket a (Nat.le_refl _) ab).mp h)
  have high := (bracket b ab (Nat.le_refl _)).mpr yes
  dsimp only
  exact ⟨by omega, by omega, fun h => by
      have := (bracket _ (by omega) (by omega)).mpr h
      omega,
    (bracket _ (by omega) (by omega)).mp (by omega)⟩

def jumpAt (find : Search) (v : Out) : Nat := find v.count 0 - 1

theorem Inverse.jump (inv : Inverse f a b find) (reg : Regular f B)
    (ab : a ≤ b) (bb : b ≤ B) (diff : (f a).count ≠ (f b).count) :
    let x := jumpAt find (f b)
    a ≤ x ∧ x < b ∧ Jump f x := by
  have := reg.count ab bb
  obtain ⟨ax, xb, no, yes⟩ := inv.edge (k := (f b).count) (z := 0) ab
    (by unfold Beyond; omega) (by unfold Beyond; omega)
  refine ⟨ax, xb, ?_⟩
  unfold Beyond at no yes
  unfold Jump jumpAt
  omega

def crossAt (find : Search) (u : Out) (k : Nat) : Nat :=
  find u.count (if u.last < k then k else k+1) - 1

theorem Inverse.across (inv : Inverse f a b find) (reg : Regular f B)
    (ab : a ≤ b) (bb : b ≤ B) (eq : (f a).count = (f b).count)
    (span : (f a).last < (f b).last ∧ (f a).last ≤ k ∧ k ≤ (f b).last) :
    let x := crossAt find (f a) k
    a ≤ x ∧ x < b ∧ Across f k x := by
  let t := if (f a).last < k then k else k+1
  have th : (f a).last < t ∧ t ≤ (f b).last ∧ k ≤ t ∧ t ≤ k + 1 := by
    unfold t; split <;> omega
  obtain ⟨ax, xb, no, yes⟩ := inv.edge (k := (f a).count) (z := t) ab
    (by unfold Beyond; omega) (by unfold Beyond; omega)
  refine ⟨ax, xb, ?_⟩
  let x := find (f a).count t - 1
  have cl := (reg.between ab bb eq ax (Nat.le_of_lt xb)).1
  have cr := (reg.between ab bb eq (show a ≤ x+1 by omega) (show x+1 ≤ b from xb)).1
  change Across f k x
  unfold Across
  dsimp only [x] at cr ⊢
  unfold Beyond at no yes
  omega

end Interval.Fast
