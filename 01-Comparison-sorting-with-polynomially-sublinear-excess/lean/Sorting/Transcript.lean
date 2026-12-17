module

public import Sorting.Insertion

@[expose] public section

/-!
# Describing comparison algorithms by their answer strings

A code supplies one bit per comparison. For any prescribed prefix there is
a single pair of different labels giving the next bit on every order that
has this prefix. Short paths in the tree repeat the root comparison.

The equivalence below also gives a way to recover an actual decision tree
from a code. All comparisons are chosen before the hidden order is supplied.
-/

namespace FiniteSorting
open Sorting

variable {n h : Nat}

def Legal (code : (Fin n → Fin n) → Fin h → Bool) : Prop :=
  (∀ r s, Function.Injective r → Function.Injective s → code r = code s → r = s) ∧
  (∀ k : Fin h, ∀ p : Fin h → Bool, ∃ a b : Fin n, a ≠ b ∧
    ∀ r, (∀ j : Fin h, j < k → code r j = p j) →
      (code r k = true ↔ r a < r b))

def test (r : Fin n → Fin n) (q : Pair n) : Bool := decide (r q.left < r q.right)

def stream (pad : Option (Pair n)) (r : Fin n → Fin n) : SortTree n → Nat → Bool
  | .leaf _, _ => pad.any (test r)
  | .ask q _ _, 0 => test r q
  | .ask q l t, k+1 => if test r q then stream pad r l k else stream pad r t k

theorem causal (d : Pair n) (t : SortTree n) (k : Nat) (p : Nat → Bool) :
    ∃ q : Pair n, ∀ r, (∀ j < k, stream (some d) r t j = p j) →
      stream (some d) r t k = test r q := by
  induction k generalizing t p with
  | zero =>
    cases t with
    | leaf => exact ⟨d, fun _ _ => by simp [stream]⟩
    | ask q => exact ⟨q, fun _ _ => by simp [stream]⟩
  | succ k ih =>
    cases t with
    | leaf => exact ⟨d, fun _ _ => by simp [stream]⟩
    | ask q l t =>
      obtain ⟨a,ha⟩ := ih (if p 0 then l else t) (fun j => p (j+1))
      refine ⟨a,fun r hr => ?_⟩
      have hq : test r q = p 0 := by simpa only [stream] using hr 0 (Nat.succ_pos k)
      have step (i : Nat) : stream (some d) r (.ask q l t) (i+1) =
          stream (some d) r (if p 0 then l else t) i := by
        rw [stream, hq]
        split <;> rfl
      rw [step]
      apply ha
      intro j hj
      rw [← step]
      exact hr _ (Nat.succ_lt_succ hj)

theorem same_output (pad : Option (Pair n)) (r s : Rank n) (t : SortTree n)
    (he : ∀ i < t.height, stream pad r t i = stream pad s t i) :
    t.run (answer r) = t.run (answer s) := by
  induction t with
  | leaf => rfl
  | ask q l t hl ht =>
    have hq : test r q = test s q := by
      simpa only [stream] using he 0 (Nat.succ_pos _)
    change (if test r q then l.run (answer r) else t.run (answer r)) =
      (if test s q then l.run (answer s) else t.run (answer s))
    rw [hq]
    split
    next h =>
      apply hl
      intro i hi
      simpa only [stream, hq, h, ite_true] using he (i+1)
        (Nat.succ_lt_succ (lt_of_lt_of_le hi (le_max_left _ _)))
    next h =>
      apply ht
      intro i hi
      simpa only [stream, hq, h, Bool.false_eq_true, ite_false] using he (i+1)
        (Nat.succ_lt_succ (lt_of_lt_of_le hi (le_max_right _ _)))

def first : SortTree n → Option (Pair n)
  | .leaf _ => none
  | .ask q _ _ => some q

def bitsOf (t : SortTree n) (r : Fin n → Fin n) (k : Fin t.height) : Bool :=
  stream (first t) r t k.val

theorem legal_bits {t : SortTree n} (ht : Correct t) : Legal (bitsOf t) := by
  unfold bitsOf
  constructor
  · intro r s hr hs he
    let a : Rank n := Equiv.ofBijective r (Finite.injective_iff_bijective.mp hr)
    let b : Rank n := Equiv.ofBijective s (Finite.injective_iff_bijective.mp hs)
    have h := same_output (first t) a b t (fun i hi => congrFun he ⟨i,hi⟩)
    rw [ht, ht] at h
    exact congrArg (fun z : Rank n => z.toFun) h
  · intro k p
    have hd : ∃ d, first t = some d := by
      cases t with
      | leaf => exact (Nat.not_lt_zero _ k.isLt).elim
      | ask q => exact ⟨q,rfl⟩
    obtain ⟨d,hd⟩ := hd
    let v : Nat → Bool := fun j => if hj : j < t.height then p ⟨j,hj⟩ else false
    obtain ⟨q,hq⟩ := causal d t k.val v
    refine ⟨q.left,q.right,q.different,fun r hr => ?_⟩
    have he := hq r (by
      intro j hj
      have hjt := hj.trans k.isLt
      rw [← hd]
      exact (hr ⟨j,hjt⟩ hj).trans (by simp [v,hjt]))
    dsimp only
    rw [hd, he]
    simp [test]

theorem encode {t : SortTree n} (ht : Correct t) :
    ∃ code : (Fin n → Fin n) → Fin t.height → Bool, Legal code :=
  ⟨bitsOf t,legal_bits ht⟩

/-- Given a syntactic prefix, construct a tree on all orders with that prefix.
If no such order exists, an arbitrary leaf suffices. -/
theorem decode {code : (Fin n → Fin n) → Fin h → Bool} (hc : Legal code)
    (fuel i : Nat) (p : Fin h → Bool) (hlen : i + fuel = h) :
    ∃ t : SortTree n, t.height ≤ fuel ∧
      ∀ r : Rank n, (∀ j : Fin h, j.val < i → code r j = p j) → t.run (answer r) = r := by
  induction fuel generalizing i p with
  | zero =>
    by_cases hp : ∃ r : Rank n, code r = p
    · obtain ⟨s,hs⟩ := hp
      refine ⟨.leaf s,le_rfl,fun r hr => ?_⟩
      change s = r
      apply Equiv.ext
      intro x
      have e := hc.1 s r s.injective r.injective (hs.trans (funext fun j => hr j
        (by have := j.isLt;omega)).symm)
      exact congrFun e x
    · refine ⟨.leaf (Equiv.refl _),le_rfl,fun r hr => ?_⟩
      exact (hp ⟨r,funext fun j => hr j (by have := j.isLt;omega)⟩).elim
  | succ d ih =>
    let k : Fin h := ⟨i,by omega⟩
    obtain ⟨a,b,hab,he⟩ := hc.2 k p
    let q : Pair n := ⟨a,b,hab⟩
    let extend := fun (v : Bool) (j : Fin h) => if j = k then v else p j
    obtain ⟨l,hl,el⟩ := ih (i+1) (extend true) (by omega)
    obtain ⟨t,ht,et⟩ := ih (i+1) (extend false) (by omega)
    refine ⟨.ask q l t,Nat.succ_le_succ (max_le hl ht),fun r hr => ?_⟩
    have bit : code r k = answer r q := by
      apply Bool.eq_iff_iff.mpr
      simpa only [answer,decide_eq_true_eq,q] using he r hr
    have next : ∀ j : Fin h, j.val < i+1 → code r j = extend (answer r q) j := by
      intro j hj
      by_cases hjk : j = k
      · subst j
        simpa only [extend,ite_true] using bit
      · have ne : j.val ≠ i := fun e => hjk (Fin.ext e)
        simpa only [extend,ite_eq_right hjk] using hr j (by omega)
    change (if answer r q then l.run (answer r) else t.run (answer r)) = r
    cases e : answer r q
    · rw [e] at next
      exact et r next
    · rw [e] at next
      exact el r next

theorem lower {code : (Fin n → Fin n) → Fin h → Bool} (hc : Legal code) : S n ≤ h := by
  obtain ⟨t,ht,hs⟩ := decode hc h 0 (fun _ => false) (zero_add h)
  exact (S_le (t := t) (fun r => hs r (fun _ hj => (Nat.not_lt_zero _ hj).elim))).trans ht

theorem minimum (n : Nat) :
    IsLeast {h : Nat | ∃ code : (Fin n → Fin n) → Fin h → Bool, Legal code} (S n) := by
  constructor
  · obtain ⟨t,ht,he⟩ := attained n
    change ∃ code : (Fin n → Fin n) → Fin (S n) → Bool, Legal code
    rw [← he]
    exact encode ht
  · rintro h ⟨code,hc⟩
    exact lower hc

end FiniteSorting
