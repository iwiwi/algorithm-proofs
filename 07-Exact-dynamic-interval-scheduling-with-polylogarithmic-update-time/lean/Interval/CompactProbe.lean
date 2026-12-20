module

public import Interval.CompactStream

@[expose] public section

namespace Interval.Compact
open Retention Fast

variable {a b B C : Nat} {l r p : Pool} {f : Fresh} {A D : List Nat}
  {g : Transition} {m : Mask}

/-- Finite specification of the lower-bound primitive. On a bracket
the returned index only depends on the values in the bracket. -/
def lower (g : Transition) (k z : Nat) : Nat → Nat
  | 0 => if Beyond k z (g 0) then 0 else 1
  | i+1 => if Beyond k z (g (i+1)) then lower g k z i else i+2

def seek (g : Transition) (b : Nat) : Search := fun k z => lower g k z b

theorem threshold {h : Transition} (reg : Regular h B) (bb : b ≤ B)
    (eq : ∀ x, a ≤ x → x ≤ b → g x = h x) : Inverse h a b (seek g b) := by
  intro k z _ yesTop
  clear yesTop
  unfold seek
  induction b with
  | zero =>
    intro x ax xb
    have e := eq x ax xb
    have : x = 0 := by omega
    subst x
    rw [lower,e]; split <;> simp_all
  | succ b ih =>
    intro x ax xb
    rw [lower,eq _ (by omega) (Nat.le_refl _)]
    split
    next yes =>
      by_cases y : x ≤ b
      · exact ih (by omega) (fun i ai ib => eq i ai (by omega)) x ax y
      · have : x = b+1 := by omega
        subst x
        have bound (i : Nat) : lower g k z i ≤ i+1 := by
          induction i with
          | zero => rw [lower]; split <;> omega
          | succ i hi => rw [lower]; split <;> omega
        exact iff_of_true (bound _) yes
    next no =>
      have band := reg xb bb
      unfold Band at band
      unfold Beyond at *
      omega

/-- Child records expose only the packed full map and the sparse marks.
The active list supplies the two ordered event queries. -/
structure Panel where
  full : Mask
  mark : Mask

def Panel.get (u : Panel) (p : Pool) (x : Nat) := (u.full x).getD (firstJob p x)

structure Represents (B : Nat) (p : Pool) (f : Fresh) (A : List Nat) (u : Panel) : Prop where
  full : ∀ x, x ≤ B → u.full x = packed (scan p x)
  mark : ValidMask B p f A u.mark

variable {u v : Panel}

theorem Represents.get (ok : Represents B p f A u) {x : Nat} (h : x ≤ B) :
    u.get p x = scan p x := by rw [Panel.get,ok.full x h,read_packed]

def sample (m : Mask) (a b : Nat) :=
  ((List.range (b+1)).find? fun x => decide (a ≤ x) && (m x).isSome).bind m

def ask (p : Pool) (f : Fresh) (m : Mask) (a b : Nat) (i j : Out) :=
  if i.count = 0 then none
  else if i.count = 1 then finishTest p f i.last j.last
  else (sample m a b).map Out.last

theorem ask_spec (ord : Sorted p) (lo : Starts B p)
    (owned : ∀ i ∈ p, f i = true → i.r ∈ A) (ok : ValidMask B p f A m)
    (ab : a ≤ b) (bb : b ≤ B) (eq : (scan p a).count = (scan p b).count) :
    Witness p f A a b (ask p f m a b (scan p a) (scan p b)) := by
  have reg := regular_scan ord lo
  unfold ask
  split
  · exact zero_test reg ab bb eq (by assumption)
  split
  · exact one_test ord lo owned ab bb eq (by assumption)
  unfold sample
  cases h : (List.range (b+1)).find? (fun x => decide (a ≤ x) && (m x).isSome) with
  | none =>
    apply high_miss reg ok ab bb eq (by omega)
    intro x ax xb
    have miss := List.find?_eq_none.mp h x (List.mem_range.mpr (by omega))
    simpa [ax] using miss
  | some x =>
    have xb := List.mem_range.mp (List.mem_of_find?_eq_some h)
    have info := List.find?_some h
    simp only [Bool.and_eq_true,decide_eq_true_eq,Option.isSome_iff_ne_none] at info
    simp only [Option.bind_some]
    cases e : m x with
    | none => exact False.elim (info.2 e)
    | some z => exact high_hit reg ok ab bb eq info.1 (by omega) e

def probe (l r : Pool) (f : Fresh) (u v : Panel) (a b : Nat) (i j : Out) :=
  match ask l f u.mark a b i j with
  | some y => some (v.get r y).last
  | none => ask r f v.mark i.last j.last (v.get r i.last) (v.get r j.last)

structure Joinable (B C : Nat) (l r : Pool) (f : Fresh) (A D : List Nat) (u v : Panel) : Prop where
  bc : B ≤ C
  le : Ends C l
  rd : ∀ z ∈ D, C ≤ z
  ls : Sorted l
  rs : Sorted r
  ll : Starts B l
  rr : Starts C r
  ownL : ∀ i ∈ l, f i = true → i.r ∈ A
  ownR : ∀ i ∈ r, f i = true → i.r ∈ D
  left : Represents B l f A u
  right : Represents C r f D v

theorem Joinable.evidence (j : Joinable B C l r f A D u v) (ab : a ≤ b) (bb : b ≤ B)
    (lc : (scan l a).count = (scan l b).count)
    (rc : (scan r (scan l a).last).count = (scan r (scan l b).last).count) :
    Evidence l r f A D a b (probe l r f u v a b (scan l a) (scan l b)) := by
  have rl := regular_scan j.ls j.ll
  have zm := (rl.between ab bb lc ab (Nat.le_refl _)).2.1
  have zc := scan_last_le j.le (Nat.le_trans bb j.bc)
  have left := ask_spec j.ls j.ll j.ownL j.left.mark ab bb lc
  have right := ask_spec j.rs j.rr j.ownR j.right.mark zm zc rc
  have h := combine_evidence j.bc j.le j.rd rl (regular_scan j.rs j.rr) ab bb lc rc left right
  unfold probe
  cases e : ask l f u.mark a b (scan l a) (scan l b) with
  | none =>
    rw [e,combineHit] at h
    simpa only [j.right.get zc,j.right.get (Nat.le_trans zm zc)] using h
  | some y =>
    rw [e,Witness] at left
    rw [e,combineHit] at h
    simpa only [j.right.get (Nat.le_trans left.2.2.2 zc)] using h

end Interval.Compact
