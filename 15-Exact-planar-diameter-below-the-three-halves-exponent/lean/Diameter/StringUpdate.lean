module

public import Diameter.Stitch
public import Diameter.Boxes

@[expose] public section

/-!
# Persistent range addition

All affected partial nodes are rebuilt by interning their new normalized
key. Work counts both recursive calls and the trie paths. All previous
names remain usable.
-/

namespace Diameter.Rope

open Range

structure Edit where
  lo : Nat
  hi : Nat
  delta : Int
  deriving Inhabited, Repr

def Edit.inc (e : Edit) (i : Nat) := if e.lo ≤ i ∧ i < e.hi then e.delta else 0

def edit (e : Edit) : Nat → Nat → Book → Rope → Meter (Book × Rope)
  | 0, a, b, x => ⟨(b,x.shift (e.inc a)),1⟩
  | h+1, a, b, x =>
    if e.hi ≤ e.lo ∨ e.hi ≤ a ∨ a+2^(h+1) ≤ e.lo then ⟨(b,x),1⟩
    else if e.lo ≤ a ∧ a+2^(h+1) ≤ e.hi then ⟨(b,x.shift e.delta),1⟩
    else
      match x with
      | leaf z => ⟨(b,leaf z),1⟩
      | fork c _ l r =>
        let u := edit e h a b (l.shift c)
        let v := edit e h (a+2^h) u.out.1 (r.shift c)
        (stitch v.out.1 u.out.2 v.out.2).add (u.work+v.work+1)

variable {h a i m cap : Nat} {x y : Rope} {b c : Book}

def nodes (e : Edit) (a h : Nat) := cost 0 h (cuts e.lo e.hi a (2^h))

theorem nodes_pos (e : Edit) (a h : Nat) : 0 < nodes e a h := by
  unfold nodes cost; omega

theorem nodes_le (e : Edit) (a h : Nat) : nodes e a h ≤ 1+4*h := by
  have := Nat.mul_le_mul_left ((0+2)*h) (cuts_le e.lo e.hi a (2^h))
  unfold nodes cost; omega

theorem nodes_step (e : Edit)
    (nd : ¬(e.hi ≤ e.lo ∨ e.hi ≤ a ∨ a+2^(h+1) ≤ e.lo))
    (nf : ¬(e.lo ≤ a ∧ a+2^(h+1) ≤ e.hi)) :
    nodes e a h + nodes e (a+2^h) h + 1 ≤ nodes e a (h+1) := by
  unfold nodes
  rw [Nat.pow_succ] at nd nf ⊢
  exact cost_split 0 h (cuts_pos nd nf)

theorem edit_ok (snd : b.Sound) (ok : Ok b h x) (e : Edit) (a : Nat) :
    Version b h (edit e h a b x).out ∧
      (edit e h a b x).out.1.size ≤ b.size+nodes e a h := by
  induction h generalizing a x b with
  | zero => exact ⟨⟨snd,.refl _,ok.shifted _⟩,Nat.le_add_right _ _⟩
  | succ h ih =>
    unfold edit
    split
    · exact ⟨⟨snd,.refl _,ok⟩,Nat.le_add_right _ _⟩
    next nd =>
      split
      · exact ⟨⟨snd,.refl _,ok.shifted _⟩,Nat.le_add_right _ _⟩
      next nf =>
        cases ok with
        | @fork _ c _ l r ll rr _ _ _ =>
          have cnt := nodes_step e nd nf
          obtain ⟨U,cu⟩ := ih snd (ll.shifted c) a
          obtain ⟨V,cv⟩ := ih U.sound ((rr.shifted c).extend U.extendsBook) (a+2^h)
          obtain ⟨R,cr⟩ := stitch_ok V.sound (U.good.extend V.extendsBook) V.good
          dsimp only [Meter.add_out]
          exact ⟨(R.before V.extendsBook).before U.extendsBook,by omega⟩

theorem edit_val_aux (c : Book) (ok : Ok b h x) (e : Edit) (lo : a ≤ i) (hi : i < a+2^h) :
    (edit e h a c x).out.2.val a h i = x.val a h i + e.inc i := by
  induction h generalizing a x b c with
  | zero =>
    have : i = a := by simp at hi; omega
    subst i
    simp only [edit,val_shift]
  | succ h ih =>
    unfold edit
    split
    · have no : ¬ (e.lo ≤ i ∧ i < e.hi) := by omega
      simp [Edit.inc,no]
    split
    · have yes : e.lo ≤ i ∧ i < e.hi := by omega
      simp [Edit.inc,yes]
    cases ok with
    | @fork _ d _ l r ll rr _ _ _ =>
      dsimp only [Meter.add_out]
      rw [stitch_val,val_fork]
      split
      next left =>
        rw [ih c (ll.shifted d) lo left,val_shift]
        omega
      next right =>
        rw [Nat.pow_succ] at hi
        have h1 : a+2^h ≤ i := by omega
        have h2 : i < a+2^h+2^h := by omega
        have t := ih (edit e h a c (l.shift d)).out.1 (rr.shifted d) h1 h2
        rw [val_shift] at t
        omega

theorem edit_val (ok : Ok b h x) (e : Edit) (lo : a ≤ i) (hi : i < a+2^h) :
    (edit e h a b x).out.2.val a h i = x.val a h i + e.inc i :=
  edit_val_aux b ok e lo hi

theorem edit_work (snd : b.Sound) (ok : Ok b h x) (e : Edit)
    (room : b.size+nodes e a h ≤ cap)
    (bound : Small (edit e h a b x).out.2 a h m) :
    (edit e h a b x).work ≤ (joinCost cap m+1)*nodes e a h := by
  induction h generalizing a x b with
  | zero =>
    have := Nat.mul_le_mul (by omega : 1 ≤ joinCost cap m+1) (nodes_pos e a 0)
    exact this
  | succ h ih =>
    have pos := Nat.mul_le_mul (by omega : 1 ≤ joinCost cap m+1) (nodes_pos e a (h+1))
    unfold edit at bound ⊢
    split
    · exact pos
    next nd =>
      split
      · exact pos
      next nf =>
        simp only [nd,nf,ite_false] at bound
        cases ok with
        | @fork _ c _ l r ll rr _ _ _ =>
          dsimp only [Meter.add_out] at bound
          obtain ⟨smallU,smallV⟩ := child_bounds _ _ _ _ _ _ bound
          have cnt := nodes_step e nd nf
          obtain ⟨U,cu⟩ := edit_ok snd (ll.shifted c) e a
          have right := (rr.shifted c).extend U.extendsBook
          obtain ⟨V,cv⟩ := edit_ok U.sound right e (a+2^h)
          have wu := ih snd (ll.shifted c) (a:=a) (by omega) smallU
          have wv := ih U.sound right (a:=a+2^h) (by omega) smallV
          have wj := stitch_work V.sound (U.good.extend V.extendsBook) V.good
            (cap:=cap) (by omega) bound
          have more := Nat.mul_le_mul_left (joinCost cap m+1) cnt
          rw [Nat.mul_succ,Nat.mul_add] at more
          dsimp only [Meter.add_work]
          omega

end Diameter.Rope
