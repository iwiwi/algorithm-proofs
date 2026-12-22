module

public import Interval.Overlay

@[expose] public section

/-!
The charge for a genuine node repair, including search, misses and stops.
On deletion we look for the old terminal rather than the deleted event's
entire preimage. Re-evaluating a possible zero-count singleton is harmless.
-/
namespace Interval

open Score

def reviseTest (prev : Transition) (y : Nat) (freshTest : Test) : Test := fun a b =>
  let u := prev a
  let v := prev b
  if u.count ≠ v.count then .divide else
  if u.last ≤ y ∧ y ≤ v.last then
    if u.last = v.last then freshTest a b else .divide
  else .keep

structure Change (B : Nat) (p q : Pool) (ks ts : List Nat) (y : Nat) : Prop where
  prior : Regular (scan p) B
  persist : ks ⊆ ts
  room : ts.length ≤ ks.length + 1
  steady : ∀ x, x ≤ B → (scan p x).last ≠ y →
    scan p x = scan q x ∧ chosen p x = chosen q x

variable {B C : Nat} {p q l r : Pool} {f : Fresh} {A D G : List Nat}
  {s t h : Page} {y d : Nat} {prev L R : Transition}

theorem change_of_delete {u v : Pool} {j : Job}
    (ord : Sorted (u ++ j :: v)) (start : Starts B (u ++ j :: v))
    (keep : G ⊆ A) (add : j.r ∈ A) (room : A.length ≤ G.length + 1) :
    Change B (u ++ j :: v) (u ++ v) (imageOf (u ++ j :: v) G)
      (imageOf (u ++ v) A) (scan v j.r).last := by
  have e : Ends j.r u := fun z hz =>
    (List.pairwise_append.mp ord).2.2 z hz j (by simp)
  refine ⟨regular_scan ord start, image_persists e keep add,
    by simpa [imageOf] using room, ?_⟩
  intro x _ ne
  exact (scan_delete u j v x).resolve_left fun h => ne h.2

def Issues (old left new : Transition) (ks ts : List Nat) (y x : Nat) : Prop :=
  Jump old x ∨ Across old y x ∨ Jump left x ∨ Jump new x ∨ Gain old new ks ts x

theorem Change.revise {ks ts : List Nat} (ch : Change B p q ks ts y) {test : Test}
    (vp : ∀ x, x ≤ B → prev x = scan p x)
    (oo : ∀ x, x ≤ B → Label p f ks x (h.get 0 B x))
    (cert : Certified B (h.get 0 B) (Label q f ts) (Causes L (scan q) ts) test) :
    Certified B (h.get 0 B) (Label q f ts)
      (Issues (scan p) L (scan q) ks ts y) (reviseTest prev y test) := by
  intro a b ab bb
  simp only [reviseTest, vp a (Nat.le_trans ab bb), vp b bb]
  split
  next ne =>
    obtain ⟨x, ax, xb, d⟩ := Score.boundary (g := fun x => (scan p x).count) ab ne
    exact ⟨x, ax, xb, .inl d⟩
  next eq' =>
    have eq := Decidable.of_not_not eq'
    split
    next inside =>
      split
      next same =>
        have body := cert a b ab bb
        cases ca : test a b <;> rw [ca, Justified] at body
        case keep => exact body
        case paint => exact body
        case divide =>
          obtain ⟨x, ax, xb, why⟩ := body
          refine ⟨x, ax, xb, .inr (.inr ?_)⟩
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
        obtain ⟨x, ax, xb, ac⟩ := ch.prior.crossing ab bb eq ⟨by omega, inside⟩
        exact ⟨x, ax, xb, .inr (.inl ac)⟩
    next outside =>
      rw [Justified]
      intro x ax xb
      have mid := ch.prior.between ab bb eq ax xb
      have bound := Nat.le_trans xb bb
      have pair := ch.steady x bound (by omega)
      have rule := oo x bound
      cases e : h.get 0 B x <;> rw [e, Label] at rule
      case none =>
        simp only [Label, Clean, ← pair.2]
        exact rule
      case some z =>
        exact ⟨rule.1.trans pair.1, rule.2.1, ch.persist rule.2.2⟩

theorem causes_le {left new : Transition} {ks : List Nat} (hl : Regular left B)
    (hn : Regular new B) :
    tally (Causes left new ks) 0 B ≤ 2 + tally (Cut new ks) 0 B := by
  have h₁ := Score.union (Jump left) (fun x => Jump new x ∨ Cut new ks x) (Nat.zero_le B)
  have h₂ := Score.union (Jump new) (Cut new ks) (Nat.zero_le B)
  have := hl.jump_le
  have := hn.jump_le
  try simp only at h₁
  unfold Causes
  omega

theorem issues_le {old left new : Transition} {ks ts : List Nat} {z : Nat}
    (ho : Regular old B) (hl : Regular left B) (hn : Regular new B) :
    tally (Issues old left new ks ts z) 0 B ≤ 7 + tally (Gain old new ks ts) 0 B := by
  have h₁ := Score.union (Jump old) (fun x => Across old z x ∨ Jump left x ∨
    Jump new x ∨ Gain old new ks ts x) (Nat.zero_le B)
  have h₂ := Score.union (Across old z) (fun x => Jump left x ∨ Jump new x ∨
    Gain old new ks ts x) (Nat.zero_le B)
  have h₃ := Score.union (Jump left) (fun x => Jump new x ∨ Gain old new ks ts x)
    (Nat.zero_le B)
  have h₄ := Score.union (Jump new) (Gain old new ks ts) (Nat.zero_le B)
  have := hl.jump_le
  have := hn.jump_le
  have := ho.jump_le
  have := ho.across_le z
  try simp only at h₁ h₂ h₃
  unfold Issues
  omega

def nodeCost (d : Nat) : Nat := 40 * (d + 1)

noncomputable def credit (d B : Nat) (p : Pool) (A : List Nat) : Nat :=
  2 * (d * slack B (scan p) (imageOf p A))

theorem no_credit (d B : Nat) (p : Pool) : credit d B p [] = 0 := by
  simp [credit, slack, imageOf]

/-- Result of one interior child join. We bill one extra unit for the
end-tree node itself, in addition to every input bisection visit. -/
structure Paid (d B : Nat) (p : Pool) (f : Fresh) (as : List Nat) (budget : Nat)
    (z : Repair) : Prop where
  correct : Overlay B p f as z.page
  bill : 1 + z.visits + credit d B p as ≤ budget

theorem JoinFacts.build (j : JoinFacts B C l r f A D s t L R)
    (width : B < 2^d) (nonzero : 0 < (A ++ D).length) :
    Paid d B (l ++ r) f (A ++ D) (nodeCost d * (A ++ D).length)
      (bisect (composeTest B C s t L R) d 0 B (.flat none)) := by
  have h := (j.certified ((Page.flat none).get 0 B)).sound width (by trivial)
  refine ⟨⟨h.ok, fun x xb => h.holds x (Nat.zero_le _) xb⟩, ?_⟩
  let ks := imageOf (l ++ r) (A ++ D)
  have lin : tally (Causes (scan l) (scan (l ++ r)) ks) 0 B +
      slack B (scan (l ++ r)) ks ≤ (A ++ D).length * 6 := by
    have := causes_le (ks := ks) j.rl j.rp
    have := j.rp.cuts_le ks
    have : ks.length = (A ++ D).length := by simp [ks, imageOf]
    unfold slack
    omega
  have rate := Nat.mul_le_mul_left d lin
  rw [Nat.mul_add, ← Nat.mul_assoc] at rate
  have bill := h.paid
  unfold credit nodeCost
  rw [Nat.mul_assoc 40, Nat.succ_mul d]
  unfold ks at rate
  omega

theorem JoinFacts.revise (j : JoinFacts B C l r f A D s t L R)
    (width : B < 2^d) (oo : Overlay B p f G h)
    (ch : Change B p (l ++ r) (imageOf p G) (imageOf (l ++ r) (A ++ D)) y)
    (vp : ∀ x, x ≤ B → prev x = scan p x) :
    Paid d B (l ++ r) f (A ++ D) (nodeCost d + credit d B p G)
      (bisect (reviseTest prev y (composeTest B C s t L R)) d 0 B h) := by
  have c := ch.revise vp oo.atPoint (j.certified (h.get 0 B))
  have z := c.sound width oo.well
  refine ⟨⟨z.ok, fun x xb => z.holds x (Nat.zero_le _) xb⟩, ?_⟩
  let ks := imageOf p G
  let ts := imageOf (l ++ r) (A ++ D)
  have lin : tally (Issues (scan p) (scan l) (scan (l ++ r)) ks ts y) 0 B +
      slack B (scan (l ++ r)) ts ≤ slack B (scan p) ks + 15 := by
    have := issues_le (ks := ks) (ts := ts) (z := y) ch.prior j.rl j.rp
    have := ch.prior.release j.rp ch.persist ch.room
      (y := y) (fun x xb h => (ch.steady x xb h).1)
    unfold ks ts at *
    omega
  have rate := Nat.mul_le_mul_left d lin
  rw [Nat.mul_add, Nat.mul_add] at rate
  have bill := z.paid
  unfold ks ts at rate
  unfold credit nodeCost
  omega

end Interval
