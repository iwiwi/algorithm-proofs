module

public import Interval.Compose

@[expose] public section

/-!
A node allocates two units of credit per unspent possible cut.
The coefficient is independent of word width in the directed variant.
-/
namespace Interval.Fast
open Score

def updateTest (d B : Nat) (old : Grid) (y : Nat) (fresh : DecideRange) :
    DecideRange := fun a b =>
  let u := old.readAt d B a
  let v := old.readAt d B b
  if u.count ≠ v.count then .cut (jumpAt (old.first d B) v)
  else if u.last ≤ y ∧ y ≤ v.last then
    if u.last = v.last then fresh a b
    else .cut (crossAt (old.first d B) u y)
  else .keep

variable {d B C y : Nat} {p q l r : Pool} {f : Fresh} {A D G : List Nat}
  {u v h : Sheets} {base : Grid} {L : Transition}

theorem update_correct {ks ts : List Nat} {fresh : DecideRange} {prev : Transition}
    (w : B < 2^d) (ch : Change B p q ks ts y) (hs : h.full.FitsGrid d B (scan p))
    (marks : ∀ x, x ≤ B → Label p f ks x (h.mask.look d 0 B x))
    (cert : Correct B (h.cell d B) prev (agree q f ts) (Causes L (scan q) ts) fresh) :
    Correct B (h.cell d B) prev (agree q f ts)
      (Issues (scan p) L (scan q) ks ts y) (updateTest d B h.full y fresh) := by
  intro a b ab bb
  have inv := inverse_grid hs w ch.prior a bb
  simp only [updateTest, hs.2 a (Nat.le_trans ab bb), hs.2 b bb]
  split
  next ne =>
    obtain ⟨ax, xb, jump⟩ := inv.jump ch.prior ab bb ne
    exact ⟨ax, xb, .inl jump⟩
  next eq' =>
    have eq := Decidable.of_not_not eq'
    split
    next inside =>
      split
      next same =>
        have body := cert a b ab bb
        cases ca : fresh a b <;> rw [ca, Reasons] at body
        case keep => exact body
        case paint => exact body
        case cut x =>
          obtain ⟨ax, xb, why⟩ := body
          refine ⟨ax, xb, .inr (.inr ?_)⟩
          rcases why with jl | jn | gain
          · exact .inl jl
          · exact .inr (.inl jn)
          refine .inr (.inr ⟨gain, ?_⟩)
          rintro ⟨k, _, ac⟩
          have c1 := ch.prior.between ab bb eq ax (Nat.le_of_lt xb)
          have c2 := ch.prior.between ab bb eq (show a ≤ x+1 by omega) (show x+1 ≤ b from xb)
          have := ac.2.1
          omega
      next diff =>
        obtain ⟨ax, xb, ac⟩ := inv.across ch.prior ab bb eq (k := y) ⟨by omega, inside⟩
        exact ⟨ax, xb, .inr (.inl ac)⟩
    next outside =>
      intro x ax xb
      have mid := ch.prior.between ab bb eq ax xb
      have bound := Nat.le_trans xb bb
      have pair := ch.steady x bound (by omega)
      have rule := marks x bound
      refine ⟨?_, (hs.2 _ bound).trans pair.1⟩
      change Label q f ts x (h.mask.look d 0 B x)
      cases e : h.mask.look d 0 B x <;> rw [e, Label] at rule
      case none =>
        simp only [Label, Clean, ← pair.2]
        exact rule
      case some z => exact ⟨rule.1.trans pair.1, rule.2.1, ch.persist rule.2.2⟩

noncomputable def bank (B : Nat) (p : Pool) (A : List Nat) : Nat :=
  2 * slack B (scan p) (imageOf p A)

theorem no_bank (B : Nat) (p : Pool) : bank B p [] = 0 := by
  simp [bank, slack, imageOf]

structure Paid (d B : Nat) (p : Pool) (f : Fresh) (A : List Nat)
    (budget : Nat) (s : Fixup) : Prop where
  good : DataOK d B p f A s.sheets
  bill : 1 + s.visits + bank B p A ≤ budget

theorem Combine.build (j : Combine d B C l r f A D u v)
    (src : base.FitsGrid d B (scan (baseOf f (l ++ r))))
    (nonzero : 0 < (A ++ D).length) :
    Paid d B (l ++ r) f (A ++ D) (32 * (A ++ D).length)
      (fix (joinTest d B C u v) d B blank base) := by
  have h := (j.correct src (blank.cell d B)).sound j.width (blank_valid ..) src.1
  refine ⟨h.done, ?_⟩
  let ks := imageOf (l ++ r) (A ++ D)
  have lin : tally (Causes (scan l) (scan (l ++ r)) ks) 0 B +
      slack B (scan (l ++ r)) ks ≤ (A ++ D).length * 6 := by
    have := causes_le (ks := ks) j.rl j.rp
    have := j.rp.cuts_le ks
    have : ks.length = (A ++ D).length := by simp [ks, imageOf]
    unfold slack
    omega
  have bill := h.cost
  unfold bank
  unfold ks at lin
  omega

theorem Combine.update (j : Combine d B C l r f A D u v)
    (src : base.FitsGrid d B (scan (baseOf f (l ++ r))))
    (old : DataOK d B p f G h)
    (ch : Change B p (l ++ r) (imageOf p G) (imageOf (l ++ r) (A ++ D)) y) :
    Paid d B (l ++ r) f (A ++ D) (32 + bank B p G)
      (fix (updateTest d B h.full y (joinTest d B C u v)) d B h base) := by
  have c := update_correct j.width ch old.full old.mask.atPoint (j.correct src (h.cell d B))
  have z := c.sound j.width old.valid src.1
  refine ⟨z.done, ?_⟩
  let ks := imageOf p G
  let ts := imageOf (l ++ r) (A ++ D)
  have lin : tally (Issues (scan p) (scan l) (scan (l ++ r)) ks ts y) 0 B +
      slack B (scan (l ++ r)) ts ≤ slack B (scan p) ks + 15 := by
    have := issues_le (ks := ks) (ts := ts) (z := y) ch.prior j.rl j.rp
    have := ch.prior.release j.rp ch.persist ch.room
      (y := y) (fun x xb h => (ch.steady x xb h).1)
    unfold ks ts at *
    omega
  have bill := z.cost
  unfold bank
  unfold ks ts at lin
  omega

def singleton (d B : Nat) (i : Job) : Sheets :=
  let g := Grid.splice (.flat none) (.flat (some ⟨1,i.r⟩)) d 0 B 0 i.l
  ⟨g,g⟩

theorem singleton_ok (w : B < 2^d) (i : Job) (f : Fresh) :
    DataOK d B [i] f [i.r] (singleton d B i) := by
  have good : (singleton d B i).mask.shape d 0 B :=
    Grid.shape_splice 0 i.l (Grid.flat_shape ..) (Grid.flat_shape ..)
  have eq (x : Nat) (xb : x ≤ B) :
      (singleton d B i).mask.look d 0 B x = if x ≤ i.l then some ⟨1,i.r⟩ else none := by
    simp [singleton, Grid.look_splice _ _ 0 i.l (Nat.zero_le _) xb (by simpa using w),
      Grid.look_flat]
  refine ⟨⟨good, ?_⟩, good, ?_⟩
  · intro x xb
    rw [eq x xb]
    split
    next hx =>
      simp [Label, scan, imageOf, hx, Nat.not_le_of_gt i.pos, Out.add]
    next hx => simp [Label, Clean, chosen, hx]
  · intro x xb
    change ((singleton d B i).mask.look d 0 B x).getD ⟨0,x⟩ = _
    rw [eq x xb]
    split <;> rename_i hx <;> simp [scan, hx, Out.add]

end Interval.Fast
