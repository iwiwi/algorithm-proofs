module

public import Interval.CompactProbe

@[expose] public section

namespace Interval.Compact
open Retention Fast Score
variable {a b B C x y : Nat} {l r p q : Pool} {f : Fresh} {A D G : List Nat}
  {u v old : Panel} {g : Transition} {m : Mask}

inductive Decision where
  | finish (result : Mask)
  | cut (x : Nat)

abbrev Rule := Nat → Nat → Decision

def RightStep (p : Pool) (f : Fresh) (ks : List Nat) (why : Nat → Prop)
    (a b : Nat) : Decision → Prop
  | .finish z => ∀ x, a ≤ x → x ≤ b → Good p f ks x (z x)
  | .cut x => a ≤ x ∧ x < b ∧ why x

def Certified (B : Nat) (p : Pool) (f : Fresh) (ks : List Nat)
    (why : Nat → Prop) (test : Rule) :=
  ∀ a b, a ≤ b → b ≤ B → RightStep p f ks why a b (test a b)

def fresh (l r : Pool) (f : Fresh) (u v : Panel) : Rule := fun a b =>
  let i := u.get l a
  let j := u.get l b
  let il := seek (u.get l) b
  if i.count ≠ j.count then .cut (jumpAt il j)
  else
    let s := (v.get r i.last).add i.count
    let t := (v.get r j.last).add j.count
    let both := liftSearch il (seek (v.get r) j.last) i.count
    if s.count ≠ t.count then .cut (jumpAt both t)
    else if s.count < 2 then .finish (fun _ => none)
    else
      match probe l r f u v a b i j with
      | none => .finish (fun _ => none)
      | some k =>
        if s.last = t.last then .finish (fun _ => some s)
        else .cut (crossAt both s k)

def freshCuts (left whole : Transition) (ks : List Nat) (x : Nat) :=
  Jump left x ∨ Jump whole x ∨ tallCut whole ks x

theorem Joinable.fresh_ok (j : Joinable B C l r f A D u v) (rp : Regular (scan (l++r)) B)
    (sub : A ++ D ⊆ G) :
    Certified B (l++r) f (imageOf (l++r) G)
      (freshCuts (scan l) (scan (l++r)) (imageOf (l++r) G)) (fresh l r f u v) := by
  intro a b ab bb
  have ac := scan_last_le j.le (Nat.le_trans ab (Nat.le_trans bb j.bc))
  have zc := scan_last_le j.le (Nat.le_trans bb j.bc)
  have rl := regular_scan j.ls j.ll
  have sl := threshold (a := a) rl bb (fun _ _ xb => j.left.get (Nat.le_trans xb bb))
  have sr := threshold (a := (scan l a).last) (regular_scan j.rs j.rr) zc
    (fun _ _ xb => j.right.get (Nat.le_trans xb zc))
  simp only [fresh,j.left.get (Nat.le_trans ab bb),j.left.get bb,
    j.right.get ac,j.right.get zc,← scan_append]
  split
  next diff =>
    obtain ⟨ax, xb, jump⟩ := sl.jump rl ab bb diff
    exact ⟨ax, xb, .inl jump⟩
  next h =>
    have lc := Decidable.of_not_not h
    have both := inverse_lift ab bb rl lc sl sr
    split
    next diff =>
      obtain ⟨ax, xb, jump⟩ := both.jump rp ab bb diff
      exact ⟨ax, xb, .inr (.inl jump)⟩
    next h' =>
      have pc := Decidable.of_not_not h'
      split
      next low =>
        intro x ax xb hi
        have mid := (rp.between ab bb pc ax xb).1
        omega
      next high =>
        have rc : (scan r (scan l a).last).count = (scan r (scan l b).last).count := by
          simp only [scan_append, Out.add] at pc
          omega
        have info := j.evidence ab bb lc rc
        cases m : probe l r f u v a b (scan l a) (scan l b) <;> rw [m,Evidence] at info
        case none => exact fun x ax xb _ => info x ax xb
        case some k =>
          obtain ⟨_, km, ka, kb⟩ := info
          have mem : k ∈ imageOf (l++r) G := List.map_subset _ sub km
          dsimp only
          split
          next eq =>
            intro x ax xb
            obtain ⟨cc, lo, hi⟩ := rp.between ab bb pc ax xb
            have fixed : scan (l ++ r) a = scan (l ++ r) x :=
              Out.ext cc.symm (by omega)
            have hk : (scan (l ++ r) a).last = k := by omega
            exact ⟨fixed,by omega,hk.symm ▸ mem⟩
          next ne =>
            obtain ⟨ax, xb, ac⟩ := both.across rp ab bb pc
              (k := k) ⟨by omega, ka, kb⟩
            have mid := (rp.between ab bb pc ax (Nat.le_of_lt xb)).1
            exact ⟨ax,xb,.inr (.inr ⟨Nat.le_trans (Nat.not_lt.mp high) (Nat.le_of_eq mid.symm),k,mem,ac⟩)⟩

end Interval.Compact
