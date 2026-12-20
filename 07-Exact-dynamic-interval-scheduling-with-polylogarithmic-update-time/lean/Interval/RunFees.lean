module

public import Interval.RunChange

@[expose] public section

/-! One page visit is a block of logarithmic time. Charge any excess
AVL work explicitly. For valid states the reserved amount suffices. -/
namespace Interval.Direct
open Rope Score Fast

variable {τ : Domain}

def depth (w : Params) := w.w+6

def fuel (w : Params) := 16*(w.n+1)

def World (w : Params) (X : Times τ) := X.length ≤ 4*w.n

def fix (w : Params) (b : Point τ) (test : Test τ) := repair test (fuel w) .bot b

def Fix.blocks (w : Params) (u : Fix τ) :=
  u.visits + (u.gluing - 46*(depth w+1)*u.visits)

structure Paid (X : Times τ) (w : Params) (B : Nat) (p : Pool) (f : Fresh)
    (A : List Nat) (budget : Nat) (s : Fix τ) : Prop where
  good : DataOK X B p f A s.table
  bill : 1 + s.blocks w + Fast.bank B p A ≤ budget

variable {X : Times τ} {w : Params} {b : Point τ} {B C : Nat} {p l r : Pool}
  {f : Fresh} {A G L R : List Nat} {u v prev : Table τ} {base : Rope τ}
  {test : Test τ} {why : Nat → Prop} {y : Point τ}

theorem World.width (world : World w X) (ok : b.Ok X) :
    b.val X + 1 < 2^depth w ∧ b.val X < fuel w := by
  have h := ok.bound
  have fit := w.fits
  have pos := w.pos
  unfold World at world
  unfold depth fuel
  rw [Nat.pow_add]
  omega

theorem Correct.apply (ok : Correct X (b.val X) p f A why test)
    (world : World w X) (ob : b.Ok X) :
    DataOK X (b.val X) p f A (fix w b test).table ∧
      (fix w b test).blocks w ≤ 1 + 2*tally why 0 (b.val X) := by
  have bounds := world.width ob
  obtain ⟨valid, visits, gluing⟩ := ok.repair_ok bounds.1 (z := .bot)
    True.intro ob (Nat.zero_le _) (Nat.le_refl _) (by rw [Point.val,Nat.zero_add]; exact bounds.2)
  exact ⟨valid, by rw [Fix.blocks, fix, Nat.sub_eq_zero_of_le gluing, Nat.add_zero]; exact visits⟩

theorem Pair.build (j : Pair X (b.val X) C l r f L R u v)
    (world : World w X) (ob : b.Ok X)
    (src : Full X (b.val X) (scan (baseOf f (l ++ r))) base)
    (nonzero : 0 < (L ++ R).length) :
    Paid X w (b.val X) (l ++ r) f (L ++ R) (32 * (L ++ R).length)
      (fix w b (joinTest base u v)) := by
  obtain ⟨good,bill⟩ := (j.correct (List.Subset.refl _) src).apply world ob
  refine ⟨good, ?_⟩
  let ks := imageOf (l ++ r) (L ++ R)
  have lin : tally (Causes (scan l) (scan (l ++ r)) ks) 0 (b.val X) +
      slack (b.val X) (scan (l ++ r)) ks ≤ (L ++ R).length * 6 := by
    have := causes_le (ks := ks) j.rl j.rp
    have := j.rp.cuts_le ks
    have : ks.length = (L ++ R).length := by simp [ks, imageOf]
    unfold slack
    omega
  unfold Fast.bank
  unfold ks at lin
  omega

theorem Pair.update (j : Pair X (b.val X) C l r f L R u v)
    (world : World w X) (ob : b.Ok X) (real : y.Real X) (sub : L ++ R ⊆ A)
    (src : Full X (b.val X) (scan (baseOf f (l ++ r))) base)
    (old : DataOK X (b.val X) p f G prev)
    (ch : Change (b.val X) p (l ++ r) (imageOf p G) (imageOf (l ++ r) A) (y.val X)) :
    Paid X w (b.val X) (l ++ r) f A (32 + Fast.bank (b.val X) p G)
      (fix w b (updateTest prev y (joinTest base u v))) := by
  obtain ⟨good, bill⟩ := (update_correct real old ch (j.correct sub src)).apply world ob
  refine ⟨good, ?_⟩
  let ks := imageOf p G
  let ts := imageOf (l ++ r) A
  have lin : tally (Issues (scan p) (scan l) (scan (l ++ r)) ks ts (y.val X)) 0 (b.val X) +
      slack (b.val X) (scan (l ++ r)) ts ≤ slack (b.val X) (scan p) ks + 15 := by
    have := issues_le (ks := ks) (ts := ts) (z := y.val X) ch.prior j.rl j.rp
    have := ch.prior.release j.rp ch.persist ch.room
      (y := y.val X) (fun x xb h => (ch.steady x xb h).1)
    unfold ks ts at *
    omega
  unfold Fast.bank
  unfold ks ts at lin
  omega

end Interval.Direct
