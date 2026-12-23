module

public import Diameter.StringQuery
public import Diameter.Champions
public import Diameter.Rotation.Target

@[expose] public section

/-!
# Suffix comparison by one mismatch

Locate the first difference by bisection on equality of prefixes.
The same procedure works on translated strings and on a subinterval
of a doubled cyclic list.
-/

namespace Diameter

namespace Strings

open Envelope

variable {X : Type}

/-- Read a position or compare two rows on a half-open interval. -/
structure Access (X : Type) where
  atIndex : X → Nat → Meter Int
  same : X → X → Nat → Nat → Meter Bool

def firstDiff (d : Access X) (x y : X) (l n : Nat) : Meter Nat :=
  bisect (fun i => d.same x y l (i+1)) l (n-l)

def earlier (d : Access X) (n : Nat) (x y : X) (l : Nat) : Meter Bool :=
  let i := firstDiff d x y l n
  if i.out < n then
    let a := d.atIndex x i.out
    let b := d.atIndex y i.out
    ⟨decide (b.out < a.out),i.work+a.work+b.work+1⟩
  else ⟨false,i.work+1⟩

structure Correct (d : Access X) (f : X → Nat → Int) (n : Nat)
    (x y : X) (c : Nat) : Prop where
  left : ∀ i, i < n → (d.atIndex x i).out = f x i ∧ (d.atIndex x i).work ≤ c
  right : ∀ i, i < n → (d.atIndex y i).out = f y i ∧ (d.atIndex y i).work ≤ c
  same : ∀ a b, a ≤ b → b ≤ n →
    ((d.same x y a b).out = true ↔ ∀ j, a ≤ j → j < b → f x j = f y j) ∧
      (d.same x y a b).work ≤ c

variable {d : Access X} {f : X → Nat → Int} {n l c : Nat} {x y : X}

theorem first_spec (ok : Correct d f n x y c) (le : l ≤ n) :
    let r := firstDiff d x y l n
    (l ≤ r.out ∧ r.out ≤ n) ∧
    (∀ i, l ≤ i → i < r.out → f x i = f y i) ∧
    (r.out < n → f x r.out ≠ f y r.out) ∧
    r.work ≤ 1+(c+1)*depth n := by
  have existsCut : ∃ k, l ≤ k ∧ k ≤ n ∧
      (∀ i, l ≤ i → i < k → f x i = f y i) ∧
      (k < n → f x k ≠ f y k) := by
    by_cases some : ∃ j, l ≤ j ∧ j < n ∧ f x j ≠ f y j
    · obtain ⟨j,hj⟩ := some
      obtain ⟨k,⟨kl,kn,ne⟩,min⟩ := Planar.least_witness
        (fun i => l ≤ i ∧ i < n ∧ f x i ≠ f y i) hj
      refine ⟨k,kl,by omega,?_,fun _ => ne⟩
      intro i li ik
      exact Classical.byContradiction fun no => (Nat.not_le.mpr ik) (min i ⟨li,by omega,no⟩)
    · exact ⟨n,le,Nat.le_refl _,fun i a b => Classical.byContradiction
        fun no => some ⟨i,a,b,no⟩,by omega⟩
  obtain ⟨k,lk,kn,eq,diff⟩ := existsCut
  have fit : n-l < 2^depth n := Nat.lt_of_le_of_lt (Nat.sub_le _ _) (depth_lt n)
  have h := bisect_spec (p:=fun i => d.same x y l (i+1)) (fee:=c) fit lk (by omega) (by
    intro i li top
    obtain ⟨test,work⟩ := ok.same l (i+1) (by omega) (by omega)
    refine ⟨test.trans ?_,work⟩
    constructor
    · intro yes
      apply Classical.byContradiction
      intro no
      exact diff (by omega) (yes k lk (by omega))
    · intro ik j lj hi
      exact eq _ lj (by omega))
  dsimp only [firstDiff]
  rw [h.1]
  exact ⟨⟨lk,kn⟩,eq,diff,h.2⟩

def compareFee (n c : Nat) := 2+(c+1)*depth n+2*c

theorem earlier_spec (ok : Correct d f n x y c) (le : l ≤ n) :
    ((earlier d n x y l).out = true ↔ ¬ Lex f n l x y) ∧
      (earlier d n x y l).work ≤ compareFee n c := by
  obtain ⟨⟨lk,kn⟩,eq,diff,w⟩ := first_spec ok le
  let k := (firstDiff d x y l n).out
  unfold earlier
  dsimp only
  split
  next before =>
    obtain ⟨ax,wx⟩ := ok.left _ before
    obtain ⟨ay,wy⟩ := ok.right _ before
    simp only [ax,ay,decide_eq_true_eq]
    refine ⟨?_,by unfold compareFee; omega⟩
    constructor
    · intro gt lex
      have := lex _ lk before eq
      omega
    · intro neg
      apply Classical.byContradiction
      intro no
      apply neg
      intro j lj jn same
      rcases Nat.lt_trichotomy j k with lt | e | gt
      · exact Int.le_of_eq (eq j lj lt)
      · subst j; exact Int.le_of_not_gt no
      · exact (diff before (same _ lk gt)).elim
  next after =>
    have lex : Lex f n l x y := by
      intro j lj jn _
      exact Int.le_of_eq (eq j lj (by omega))
    exact ⟨iff_of_false (by simp) (fun h => h lex),by dsimp only; unfold compareFee; omega⟩

/-- A contiguous view with its starting offset in the stored string.
A translation is made on a root record, without touching descendants. -/
def ropes (base height : Nat) : Access Rope where
  atIndex x i := (x.atPos 0 height (base+i)).add 1
  same x y l u := (Rope.equal (base+l) (base+u) height 0 x y).add 2

def ropeFee (h : Nat) := 3+4*h

theorem ropes_ok {x y : Rope} {b : Book} {h base n : Nat} (snd : b.Sound)
    (a : Rope.Ok b h x) (g : Rope.Ok b h y) (inside : base+n ≤ 2^h) :
    Correct (ropes base h) (fun z i => z.val 0 h (base+i)) n x y (ropeFee h) where
  left i _ := by
    obtain ⟨ans,w⟩ := Rope.point a 0 (base+i)
    exact ⟨ans,by simp only [ropes,Meter.add_work,ropeFee]; omega⟩
  right i _ := by
    obtain ⟨ans,w⟩ := Rope.point g 0 (base+i)
    exact ⟨ans,by simp only [ropes,Meter.add_work,ropeFee]; omega⟩
  same l u _ bound := by
    have cost := Rope.equal_fee h (base+l) (base+u) 0 x y
    simp only [ropes,Meter.add_out,Meter.add_work]
    refine ⟨?_,by unfold ropeFee; omega⟩
    rw [Rope.equal_inside snd a g (by omega)]
    constructor
    · intro eq i li iu
      exact eq _ (by omega) (by omega)
    · intro eq i li iu
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : base ≤ i)
      exact eq j (by omega) (by omega)

end Strings
end Diameter
