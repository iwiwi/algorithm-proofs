module

public import Interval.CompactFresh

@[expose] public section

namespace Interval.Compact
open Retention Fast Score
variable {a b B C x y : Nat} {l r p q : Pool} {f : Fresh} {A D G : List Nat}
  {u v old : Panel} {g : Transition} {m : Mask}

def oldGet (m : Mask) (x : Nat) := (m x).getD ⟨1,0⟩

theorem old_value (h : Represents B p f G old) (xb : x ≤ B) :
    oldGet old.full x = if (scan p x).count < 2 then ⟨1,0⟩ else scan p x := by
  rw [oldGet,h.full x xb,packed]
  split <;> rfl

theorem low_seek (h : Represents B p f G old) (bb : b ≤ B) :
    seek (oldGet old.full) b 1 0 = seek (scan p) b 1 0 := by
  unfold seek
  have atX (x : Nat) (xb : x ≤ B) :
      Beyond 1 0 (oldGet old.full x) ↔ Beyond 1 0 (scan p x) := by
    rw [old_value h xb]
    unfold Beyond
    split <;> (try dsimp) <;> omega
  induction b with
  | zero => simp only [lower,atX _ bb]
  | succ b ih =>
    simp only [lower,atX _ bb,ih (by omega)]

def revise (old : Panel) (y : Nat) (next : Rule) : Rule := fun a b =>
  let prev := oldGet old.full
  let i := prev a
  let j := prev b
  if i.count < 2 then .finish (fun _ => none)
  else if j.count < 2 then .cut (seek prev b 1 0 - 1)
  else if i.count ≠ j.count then .cut (jumpAt (seek prev b) j)
  else if i.last ≤ y ∧ y ≤ j.last then
    if i.last = j.last then next a b
    else .cut (crossAt (seek prev b) i y)
  else .finish old.mark

def deleteCuts (prior left now : Transition) (ks ts : List Nat) (y x : Nat) :=
  Jump prior x ∨ Across prior y x ∨ Jump left x ∨ Jump now x ∨ added prior now ks ts x

theorem deletion (h : Represents B p f G old)
    (ch : Change B p q (imageOf p G) (imageOf q A) y)
    (ord : Sorted p) (sub : q ⊆ p) {next : Rule}
    (cert : Certified B q f (imageOf q A) (freshCuts g (scan q) (imageOf q A)) next) :
    Certified B q f (imageOf q A)
      (deleteCuts (scan p) g (scan q) (imageOf p G) (imageOf q A) y) (revise old y next) := by
  intro a b ab bb
  simp only [revise,old_value h bb,old_value h (Nat.le_trans ab bb)]
  by_cases lh : (scan p a).count < 2
  · rw [ite_eq_left lh,ite_eq_left (show (⟨1,0⟩ : Out).count < 2 by decide)]
    intro x ax xb hi
    have := (ch.prior.count ax (Nat.le_trans xb bb)).1
    have := count_le sub ord x
    omega
  rw [ite_eq_right lh,ite_eq_right lh]
  by_cases rh : (scan p b).count < 2
  · rw [ite_eq_left rh,ite_eq_left (show (⟨1,0⟩ : Out).count < 2 by decide),low_seek h bb]
    have inv := threshold (a := a) ch.prior bb (g := scan p) (fun _ _ _ => rfl)
    obtain ⟨ax,xb,no,yes⟩ := inv.edge (k := 1) (z := 0) ab
      (by unfold Beyond; omega) (by unfold Beyond; omega)
    refine ⟨ax,xb,.inl ?_⟩
    unfold Beyond at no yes
    unfold Jump
    omega
  rw [ite_eq_right rh,ite_eq_right rh]
  have inv := threshold (a := a) ch.prior bb (g := oldGet old.full) (by
    intro x _ xb
    rw [old_value h (Nat.le_trans xb bb),ite_eq_right]
    have := (ch.prior.count xb bb).1
    omega)
  split
  next ne =>
    obtain ⟨ax,xb,jp⟩ := inv.jump ch.prior ab bb ne
    exact ⟨ax,xb,.inl jp⟩
  next eq' =>
    have eq := Decidable.of_not_not eq'
    split
    next inside =>
      split
      next same =>
        have body := cert a b ab bb
        cases ca : next a b <;> rw [ca,RightStep] at body
        case finish => exact body
        case cut x =>
          obtain ⟨ax,xb,why⟩ := body
          refine ⟨ax,xb,.inr (.inr ?_)⟩
          rcases why with jl | jn | gain
          · exact .inl jl
          · exact .inr (.inl jn)
          refine .inr (.inr ⟨gain, ?_⟩)
          rintro ⟨_,k,_,ac⟩
          have c1 := ch.prior.between ab bb eq ax (Nat.le_of_lt xb)
          have c2 := ch.prior.between ab bb eq (show a ≤ x+1 by omega) xb
          have := ac.2.1
          omega
      next diff =>
        obtain ⟨ax,xb,ac⟩ := inv.across ch.prior ab bb eq (k := y) ⟨by omega, inside⟩
        exact ⟨ax,xb,.inr (.inl ac)⟩
    next outside =>
      intro x ax xb
      have mid := ch.prior.between ab bb eq ax xb
      have bound := Nat.le_trans xb bb
      have pair := ch.steady x bound (by omega)
      have rule := h.mark x bound
      cases e : old.mark x <;> rw [e,Good] at rule
      case none =>
        simp only [Good,Clean,← pair.2,← pair.1]
        exact rule
      case some z => exact ⟨rule.1.trans pair.1, rule.2.1, ch.persist rule.2.2⟩

end Interval.Compact
