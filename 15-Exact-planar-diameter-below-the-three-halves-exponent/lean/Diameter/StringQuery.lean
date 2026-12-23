module

public import Diameter.StringTree
public import Diameter.Boxes

@[expose] public section

/-!
# Exact comparison of aligned substrings

Matching subtrees are compared by their names and initial values.
Scanning two boundary paths suffices for a general interval. The cost
bound counts both paths even when one comparison already fails.
-/

namespace Diameter.Rope

open Range

def equal (l u : Nat) : Nat → Nat → Rope → Rope → Meter Bool
  | 0, a, x, y => ⟨decide (l ≤ a ∧ a < u → x.first = y.first),1⟩
  | h+1, a, x, y =>
    if u ≤ l ∨ u ≤ a ∨ a+2^(h+1) ≤ l then ⟨true,1⟩
    else if l ≤ a ∧ a+2^(h+1) ≤ u then
      ⟨decide (x.first = y.first ∧ x.tag = y.tag),1⟩
    else
      match x, y with
      | .fork c _ m n, .fork d _ p q =>
        let t := equal l u h a (m.shift c) (p.shift d)
        let s := equal l u h (a+2^h) (n.shift c) (q.shift d)
        ⟨t.out && s.out,t.work+s.work+1⟩
      | _, _ => ⟨false,1⟩

variable {b : Book} {h a i l u : Nat} {x y : Rope}

theorem equal_spec (snd : b.Sound) (ok : Ok b h x) (ok' : Ok b h y) (l u a : Nat) :
    (equal l u h a x y).out = true ↔
      ∀ i, a ≤ i → i < a+2^h → l ≤ i → i < u → x.val a h i = y.val a h i := by
  induction h generalizing a x y with
  | zero =>
    rw [equal]
    simp only [decide_eq_true_eq,Nat.pow_zero]
    constructor
    · intro e i lo hi l' u'
      have : i = a := by omega
      subst i
      rw [ok.head a,ok'.head a]
      exact e ⟨l',u'⟩
    · rintro e ⟨p,q⟩
      rw [←ok.head a,←ok'.head a]
      exact e a (Nat.le_refl _) (Nat.lt_succ_self a) p q
  | succ h ih =>
    unfold equal
    split
    · exact iff_of_true rfl (fun _ _ _ _ _ => by omega)
    split
    · simp only [decide_eq_true_eq]
      constructor
      · rintro ⟨e,t⟩ i _ _ _ _
        exact same_tree snd ok ok' t e _ _
      · intro e
        exact names_of_equal ok ok' (fun i l r => e i l r (by omega) (by omega))
    cases ok with
    | @fork _ v _ m n m1 n1 _ _ _ =>
      cases ok' with
      | @fork _ w _ p q p1 q1 _ _ _ =>
        have t := ih (m1.shifted v) (p1.shifted w) a
        have s := ih (n1.shifted v) (q1.shifted w) (a+2^h)
        dsimp only
        rw [Bool.and_eq_true,t,s]
        simp only [val_shift, val_fork]
        constructor
        · rintro ⟨e,f⟩ i lo hi li iu
          rw [Nat.pow_succ] at hi
          split
          next lt => have := e i lo lt li iu; omega
          next ge => have := f i (by omega) (by omega) li iu; omega
        · intro e
          constructor
          · intro i lo hi li iu
            have := e i lo (by rw [Nat.pow_succ]; omega) li iu
            simp only [hi,ite_true] at this
            omega
          · intro i lo hi li iu
            have := e i (by omega) (by rw [Nat.pow_succ]; omega) li iu
            simp only [Nat.not_lt.mpr lo,ite_false] at this
            omega

theorem equal_work (h l u a : Nat) (x y : Rope) :
    (equal l u h a x y).work ≤ cost 0 h (cuts l u a (2^h)) := by
  induction h generalizing a x y with
  | zero => simp [equal,cost]
  | succ h ih =>
    unfold equal
    split
    · simp [cost]
    next nd =>
      split
      · simp [cost]
      next nf =>
        split
        next v _ m n w _ p q =>
          dsimp only
          rw [Nat.pow_succ] at nd nf ⊢
          exact Nat.le_trans (Nat.succ_le_succ (Nat.add_le_add
            (ih a (m.shift v) (p.shift w)) (ih (a+2^h) (n.shift v) (q.shift w))))
            (cost_split 0 h (cuts_pos nd nf))
        · simp [cost]

theorem equal_fee (h l u a : Nat) (x y : Rope) :
    (equal l u h a x y).work ≤ 1+4*h := by
  have t := equal_work h l u a x y
  have bound := Nat.mul_le_mul_left ((0+2)*h) (cuts_le l u a (2^h))
  unfold cost at t
  omega

/-- A contiguous interval within a complete power-of-two enclosure. -/
theorem equal_inside (snd : b.Sound) (ok : Ok b h x) (ok' : Ok b h y)
    (bound : u ≤ 2^h) :
    (equal l u h 0 x y).out = true ↔
      ∀ i, l ≤ i → i < u → x.val 0 h i = y.val 0 h i := by
  rw [equal_spec snd ok ok']
  constructor
  · exact fun e i a b => e i (Nat.zero_le _) (by omega) a b
  exact fun e i _ _ => e i

end Diameter.Rope
