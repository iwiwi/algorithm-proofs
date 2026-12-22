module
public import Reach.Bonds

@[expose] public section

/-! Charge the portal forest by marked vertices in a least populated
residue class. List lengths support disjoint unions of dual components. -/
namespace Reach.Portal

def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => total f k + f k

theorem one_extra {f g : Nat → Nat} {i : Nat}
    (h : ∀ a, f a = if i = a then g a + 1 else g a) (k : Nat) :
    total f k = total g k + if i < k then 1 else 0 := by
  induction k with
  | zero => simp [total]
  | succ k ih =>
    rw [total,total,ih,h k]
    split <;> split <;> split <;> omega

theorem pigeonhole (f : Nat → Nat) {k : Nat} (pos : 0 < k) :
    ∃ i, i < k ∧ k*f i ≤ total f k := by
  suffices ∃ i, i < k ∧ ∀ j, j < k → f i ≤ f j by
    obtain ⟨i,l,low⟩ := this
    have aux (m : Nat) (le : m ≤ k) : m*f i ≤ total f m := by
      induction m with
      | zero => simp [total]
      | succ m ih =>
        rw [total,Nat.succ_mul]
        exact Nat.add_le_add (ih (by omega)) (low m le)
    exact ⟨i,l,aux k (Nat.le_refl _)⟩
  induction k with
  | zero => contradiction
  | succ k ih =>
    by_cases z : k = 0
    · subst k
      exact ⟨0,by omega,fun j h => by rw [show j = 0 by omega]; exact Nat.le_refl _⟩
    obtain ⟨i,l,m⟩ := ih (by omega)
    by_cases f1 : f i ≤ f k
    · refine ⟨i,by omega,?_⟩
      intro j hj
      by_cases eq : j = k
      · exact eq.symm ▸ f1
      · exact m _ (by omega)
    · refine ⟨k,by omega,?_⟩
      intro j hj
      by_cases eq : j = k
      · subst j; exact Nat.le_refl _
      · exact Nat.le_trans (Nat.le_of_not_ge f1) (m _ (by omega))

variable {V E : Type}

def bucket (L : List V) (d : V → Nat) (R i : Nat) :=
  L.filter (fun v => decide (d v % R = i))

theorem sparse (L : List V) (d : V → Nat) {R : Nat} (pos : 0 < R) :
    ∃ i, i < R ∧ R * (bucket L d R i).length ≤ L.length := by
  have full : total (fun i => (bucket L d R i).length) R = L.length := by
    induction L with
    | nil =>
      suffices ∀ m, total (fun _ => 0) m = 0 by simpa [bucket] using this R
      intro m
      induction m with
      | zero => rfl
      | succ m h => simp [total,h]
    | cons x xs ih =>
      have diff (a : Nat) : (bucket (x::xs) d R a).length =
          if d x % R = a then (bucket xs d R a).length + 1 else (bucket xs d R a).length := by
        by_cases eq : d x % R = a <;> simp [bucket,eq]
      rw [one_extra (f := fun i => (bucket (x::xs) d R i).length)
            (g := fun i => (bucket xs d R i).length) diff,ih,
          ite_eq_left (Nat.mod_lt _ pos)]
      rfl
  rw [← full]
  exact pigeonhole _ pos

theorem window (m : Nat) {i R : Nat} (l : i < R) :
    ∃ h, h ≤ m ∧ m < h + R ∧ (h = 0 ∨ h % R = i) := by
  by_cases low : m < i
  · exact ⟨0,by omega,by omega,.inl rfl⟩
  have eq := Nat.div_add_mod (m-i) R
  have u := Nat.mod_lt (m-i) (show 0 < R by omega)
  refine ⟨i + R*((m-i)/R),by omega,by omega,.inr ?_⟩
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt l]

theorem from_buckets {D : Rel V} {d : V → Nat} {r : V} {i R : Nat}
    {endpts : E → Rel V} {contact : Rel E} {f : V → V}
    (plane : BondInput D endpts contact) (sym : Undir D)
    (lev : Levels D r d) (l : i < R) (fix : ∀ x, f (f x) = f x)
    (lvl : ∀ x, d (f x) = d x)
    (fiber : ∀ x y, f x = f y → Path (fun u v => D u v ∧ f u = f v) x y)
    (same : ∀ x y, D x y → d x % R = i → d x = d y → f x = f y) :
    Setup D d f R := by
  refine ⟨fix,lvl,fiber,?_⟩
  intro x
  obtain ⟨h,a,b,sel⟩ := window (d x) l
  refine ⟨h,a,b,?_⟩
  intro y z sy sz dy dz
  apply identification plane sym lev _ sy sz dy dz
  intro w v e dw dv
  rcases sel with zero | code
  · rw [lev.noOther _ (dw.trans zero),lev.noOther _ (dv.trans zero)]
  · exact same w v e (dw.symm ▸ code) (dw.trans dv.symm)

end Reach.Portal
