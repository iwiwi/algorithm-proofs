module

public import Diameter.Short.OneSided
public import Diameter.Short.Sheet

@[expose] public section

/-!
# Lexicographic order against one stored candidate
-/

namespace Diameter.Short

open Meter RowTable Envelope Names Planar.QCircuit

abbrev Saved := View × Marks

def save (a : Library) (n : Nat) (x : View) : Meter Saved :=
  let r := mark a n x
  ⟨(x,r.out),r.work+2⟩

def mismatch (a : Library) (n : Nat) (r : Marks) (y : View) :=
  bisect (same a r y) 0 n

def judge (a : Library) (n : Nat) (x : Saved) (y : View) : Meter (Bool × Bool) :=
  let k := mismatch a n x.2 y
  if k.out < n then
    let u := offset a x.1 k.out
    let v := offset a y k.out
    ⟨(decide (u.out ≤ v.out),decide (v.out ≤ u.out)),k.work+u.work+v.work+5⟩
  else ⟨(true,true),k.work+1⟩

def mismatchFee (n t b : Nat) := 1+(checkFee n t b+1)*depth n

def judgeFee (n t b : Nat) := mismatchFee n t b+(evalFee t+2)+(evalFee t+2)+5

def resolver (a : Library) (n : Nat) (r : X → View) : Indexing X Saved where
  get x i := (point a (r x) i).add 2
  make x := (save a n (r x)).add 2
  le x y := let z := judge a n x (r y); ⟨z.out.1,z.work+3⟩
  back x y := let z := judge a n x (r y); ⟨z.out.2,z.work+3⟩

variable {X : Type} {a : Library} {o : X → View} {n t b h v k r : Nat}
  {f : X → Nat → Int} {x y : X}

theorem lex_first {j : Nat} (lt : j < n)
    (same : ∀ i, i < j → f x i = f y i) (bad : f x j ≠ f y j) :
    f x j ≤ f y j ↔ Lex f n 0 x y := by
  constructor
  · intro low i _ _ agree
    rcases Nat.lt_trichotomy i j with s|e|l
    · exact Int.le_of_eq (same _ s)
    · subst i;exact low
    exact (bad (agree j (Nat.zero_le _) l)).elim
  intro pre
  exact pre _ (Nat.zero_le _) lt (fun i _ l => same i l)

variable (dx : Describes a (o x) (f x) n t b)
  (dy : Describes a (o y) (f y) n t b)
include dx dy in
theorem mismatch_spec :
    let z := mismatch a n (mark a n (o x)).out (o y)
    z.out ≤ n ∧
    (∀ i, i < z.out → delta f x i = delta f y i) ∧
    (z.out < n → delta f x z.out ≠ delta f y z.out) ∧
    z.work ≤ mismatchFee n t b := by
  let p := same a (mark a n (o x)).out (o y)
  have cert (i : Nat) (hi : i < n) :
      ((p i).out = true ↔ ∀ j, j < i+1 → delta f x j = delta f y j) ∧
         (p i).work ≤ checkFee n t b := same_specification dx dy hi
  obtain ⟨bound,ord,w⟩ := locate (p:=p) (depth_lt n) (fun i hi => (cert i hi).2)
    (fun i j ij hj yes => (cert i (by omega)).1.mpr
      (fun l m => (cert j hj).1.mp yes l (by omega)))
  have agree (i) (hi : i < (bisect p 0 n).out) : delta f x i = delta f y i :=
    (cert i (by omega)).1.mp ((ord i (by omega)).mpr hi) i (Nat.lt_succ_self _)
  refine ⟨bound,agree,?_,w⟩
  change (bisect p 0 n).out < n →
    delta f x (bisect p 0 n).out ≠ delta f y (bisect p 0 n).out
  intro lt eq
  apply Nat.lt_irrefl (bisect p 0 n).out
  apply (ord _ lt).mp
  apply (cert _ lt).1.mpr
  intro i hi
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with e|l
  · subst i;exact eq
  exact agree i l

include dx dy in
theorem judge_spec :
    let z := judge a n (save a n (o x)).out (o y)
    (z.out.1 = true ↔ Lex (delta f) n 0 x y) ∧
    (z.out.2 = true ↔ Lex (delta f) n 0 y x) ∧ z.work ≤ judgeFee n t b := by
  obtain ⟨bound,prev,ne,w⟩ := mismatch_spec dx dy
  dsimp only [judge,save]
  split
  next lt =>
    obtain ⟨l,c⟩ := value_spec dx _ lt
    obtain ⟨r,d⟩ := value_spec dy _ lt
    simp only [l,r,decide_eq_true_eq]
    exact ⟨lex_first lt prev (ne lt),lex_first lt
      (fun i hi => (prev i hi).symm) (Ne.symm (ne lt)),by dsimp only [judgeFee];omega⟩
  next late =>
    exact ⟨iff_of_true rfl (fun j _ hj _ => Int.le_of_eq (prev j (by omega))),
      iff_of_true rfl (fun j _ hj _ => Int.le_of_eq (prev j (by omega)).symm),
      by dsimp only [judgeFee];omega⟩

theorem resolve (ok : ∀ x, Describes a (o x) (f x) n t b) (bound : a.size ≤ h) :
    Valid (resolver a n o) f n (judgeFee n t b+3) (evalFee t+2) (markFee n t h+2+2) where
  get x i hi := ⟨(ok x).exact _ hi,by
    rw [resolver,add_work]
    have c := raw_work (ok x).good (ok x).ports (o x).l i
    unfold point
    omega⟩
  make x := by
    dsimp only [resolver,save,Meter.add_work]
    have := mark_work (ok x) bound
    omega
  le x y := ⟨(judge_spec (ok x) (ok y)).1,
    Nat.add_le_add_right (judge_spec (ok x) (ok y)).2.2 _⟩
  back x y := ⟨(judge_spec (ok x) (ok y)).2.1,
    Nat.add_le_add_right (judge_spec (ok x) (ok y)).2.2 _⟩

def namingFee (v n t b h r k : Nat) :=
  sheetFee v n (judgeFee n t b+3) (evalFee t+2) (markFee n t h+2+2) r k

theorem naming {I : Index X v} (ok : ∀ x, Describes a (o x) (f x) n t b)
    (bound : a.size ≤ h) (ne : 0 < n) (cap : v < 2^k) (lim : Counts f n r) :
    let z := sheet I (resolver a n o) n
    z.out.Right n f ∧ z.out.count ≤ r ∧ z.work ≤ namingFee v n t b h r k :=
  spec (resolve ok bound) ne cap lim

end Diameter.Short
