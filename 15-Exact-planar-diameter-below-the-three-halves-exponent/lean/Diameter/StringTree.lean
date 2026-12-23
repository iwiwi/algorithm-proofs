module

public import Diameter.Intern

@[expose] public section

/-!
# Strings with constant-time uniform translation

At a binary node the two children are relative to the node's first entry.
The left child starts at zero. The right child starts at the increment
between the two children's first entries. The name records this increment
and both child names. Translating a root changes one stored integer.
-/

namespace Diameter

inductive Rope where
  | leaf (value : Int)
  | fork (first : Int) (id : Nat) (left right : Rope)
  deriving Inhabited

namespace Rope

def first : Rope → Int
  | leaf z => z
  | fork a _ _ _ => a

def tag : Rope → Nat
  | leaf _ => 0
  | fork _ i _ _ => i

def shift (x : Rope) (d : Int) : Rope :=
  match x with
  | leaf z => leaf (z+d)
  | fork a i l r => fork (a+d) i l r

@[simp] theorem tag_shift (x : Rope) (d : Int) : (x.shift d).tag = x.tag := by
  cases x <;> rfl

@[simp] theorem first_shift (x : Rope) (d : Int) : (x.shift d).first = x.first+d := by
  cases x <;> rfl

/-- A valid tree has exactly 2^h positions. The table has all its names. -/
inductive Ok (b : Book) : Nat → Rope → Prop
  | leaf (z : Int) : Ok b 0 (.leaf z)
  | fork {h : Nat} {z : Int} {i : Nat} {l r : Rope}
    (lo : Ok b h l) (hi : Ok b h r)
    (first : l.first = 0) (pos : 0 < i) (key : b.name (tuple l.tag r.tag r.first) = i) :
    Ok b (h+1) (.fork z i l r)

variable {b c : Book} {h a i : Nat} {x y : Rope} {v w : Int}

theorem Ok.extend (ok : Ok b h x) (m : b.Extends c) : Ok c h x := by
  induction ok with
  | leaf z => exact .leaf z
  | fork _ _ l p k ih jh =>
    exact .fork ih jh l p ((m.keep _ (by rw [k]; exact p)).trans k)

theorem Ok.shifted (ok : Ok b h x) (d : Int) : Ok b h (x.shift d) := by
  cases ok with
  | leaf => exact .leaf _
  | fork l r a p k => exact .fork l r a p k

theorem Ok.limit (ok : Ok b h x) (snd : b.Sound) : x.tag ≤ b.size := by
  cases ok with
  | leaf => exact Nat.zero_le _
  | fork l r a p k => exact k ▸ snd.range _

/-- Semantics of a stored string beginning at coordinate a. -/
def val (x : Rope) (a h i : Nat) : Int :=
  match x with
  | leaf z => z
  | fork z _ l r =>
    let mid := a + 2^(h-1)
    if i < mid then z + val l a (h-1) i else z + val r mid (h-1) i

@[simp] theorem val_shift (x : Rope) (d : Int) (a h i : Nat) :
    (x.shift d).val a h i = x.val a h i + d := by
  cases x with
  | leaf => rfl
  | fork => simp only [shift,val]; split <;> omega

@[simp] theorem val_fork {id : Nat} {l r : Rope} :
    (fork v id l r).val a (h+1) i =
      if i < a+2^h then v+l.val a h i else v+r.val (a+2^h) h i := by
  rw [val,Nat.add_sub_cancel]

theorem Ok.head (ok : Ok b h x) (a : Nat) : x.val a h a = x.first := by
  induction ok generalizing a with
  | leaf => rfl
  | @fork h _ _ _ _ l r z p k ih jh =>
    have t := Nat.two_pow_pos h
    rw [val_fork]
    split
    · rw [ih,z,Int.add_zero]; rfl
    · omega

/-- Soundness of normalized equality, with no probability of collision. -/
theorem same_name (snd : b.Sound) (l : Ok b h x) (r : Ok b h y) (e : x.tag = y.tag)
    (a i : Nat) : x.val a h i - x.first = y.val a h i - y.first := by
  induction l generalizing y a with
  | leaf =>
    cases r
    simp [val,first]
  | @fork h z id u v h1 h2 start pos k ih jh =>
    cases r with
    | @fork _ w jd s t g1 g2 head _ key =>
      change id = jd at e
      have te := snd.injective _ _ (by rw [k]; exact pos) (k.trans (e.trans key.symm))
      obtain ⟨uid,vid,d⟩ := tuple_injective te
      have U := ih g1 uid a
      have V := jh g2 vid (a+2^h)
      simp only [val_fork,first]
      split <;> omega

theorem same_tree (snd : b.Sound) (l : Ok b h x) (r : Ok b h y)
    (e : x.tag = y.tag) (z : x.first = y.first) (a i : Nat) :
    x.val a h i = y.val a h i := by
  have := same_name snd l r e a i
  omega

/-- Completeness of exact naming. This direction bounds the work of a
comparison that happens to see a long stretch of equal values. -/
theorem names_of_equal (l : Ok b h x) (r : Ok b h y)
    (e : ∀ i, a ≤ i → i < a+2^h → x.val a h i = y.val a h i) :
    x.first = y.first ∧ x.tag = y.tag := by
  have hf : x.first = y.first := by
    have z := Nat.two_pow_pos h
    rw [←l.head a,←r.head a]
    exact e a (Nat.le_refl _) (by omega)
  refine ⟨hf,?_⟩
  induction l generalizing y a with
  | leaf => cases r; rfl
  | @fork h z id u v h1 h2 start pos k ih jh =>
    cases r with
    | @fork _ w jd s t g1 g2 head _ key =>
      change z = w at hf
      subst w
      have el (i) (lo : a ≤ i) (hi : i < a+2^h) : u.val a h i = s.val a h i := by
        have eq := e i lo (by rw [Nat.pow_succ]; omega)
        simp only [val_fork,hi,ite_true] at eq
        omega
      have er (i) (lo : a+2^h ≤ i) (hi : i < a+2^h+2^h) :
          v.val (a+2^h) h i = t.val (a+2^h) h i := by
        have eq := e i (by omega) (by rw [Nat.pow_succ]; omega)
        simp only [val_fork,Nat.not_lt.mpr lo,ite_false] at eq
        omega
      have vr : v.first = t.first := by
        rw [←h2.head (a+2^h),←g2.head (a+2^h)]
        exact er _ (Nat.le_refl _) (Nat.lt_add_of_pos_right (Nat.two_pow_pos _))
      have eu := ih g1 el (start.trans head.symm)
      have ev := jh g2 er vr
      rw [eu,ev,vr] at k
      exact k.symm.trans key

theorem names_of_shift (l : Ok b h x) (r : Ok b h y)
    (e : ∀ i, a ≤ i → i < a+2^h → x.val a h i - x.first = y.val a h i - y.first) :
    x.tag = y.tag := by
  let d := y.first - x.first
  have t := names_of_equal (a:=a) (l.shifted d) r (fun i lo hi =>
    by rw [val_shift]; unfold d; have := e i lo hi; omega)
  simpa using t.2

/-- Costed point access. -/
def atPos (x : Rope) (a h i : Nat) : Meter Int :=
  match x with
  | leaf z => ⟨z,1⟩
  | fork z _ l r =>
    let mid := a + 2^(h-1)
    let q := if i < mid then atPos l a (h-1) i else atPos r mid (h-1) i
    ⟨z+q.out,q.work+1⟩

theorem point (l : Ok b h x) (a i : Nat) :
    (x.atPos a h i).out = x.val a h i ∧ (x.atPos a h i).work ≤ 1+h := by
  induction l generalizing a with
  | leaf => exact ⟨rfl,Nat.le_refl _⟩
  | @fork h z id u v h1 h2 start pos k ih jh =>
    simp only [atPos,Nat.add_sub_cancel,val_fork]
    split
    · have := ih a; constructor <;> omega
    · have := jh (a+2^h); constructor <;> omega

end Rope
end Diameter
