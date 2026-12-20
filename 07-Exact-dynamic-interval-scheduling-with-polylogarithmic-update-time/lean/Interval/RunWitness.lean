module

public import Interval.RunRepair

@[expose] public section

/-!
A witness supplied by an adjacent table may be in a gap of the
first output map. Membership and bracketing are both necessary.
-/
namespace Interval.Direct
open Rope

variable {τ : Domain}

structure Pair (X : Times τ) (B C : Nat) (l r : Pool) (f : Fresh)
    (L R : List Nat) (u v : Table τ) : Prop where
  bc : B ≤ C
  le : Ends C l
  rd : ∀ z ∈ R, C ≤ z
  rl : Regular (scan l) B
  rr : Regular (scan r) C
  rp : Regular (scan (l ++ r)) B
  left : DataOK X B l f L u
  right : DataOK X C r f R v

def probe (u v : Table τ) (a b z w : Point τ) : Option (Point τ) :=
  match extract a b u.mask with
  | some h => some (v.full.read h.last).last
  | none => (extract z w v.mask).map Value.last

def Evidence (X : Times τ) (p : Pool) (f : Fresh) (A : List Nat)
    (a b : Nat) : Option (Point τ) → Prop
  | none => ∀ x, a ≤ x → x ≤ b → Clean p f x
  | some k => k.Real X ∧ 0 < (scan p a).count ∧ k.val X ∈ imageOf p A ∧
    (scan p a).last ≤ k.val X ∧ k.val X ≤ (scan p b).last

variable {X : Times τ} {B C : Nat} {l r p : Pool} {f : Fresh}
  {A L R : List Nat} {u v : Table τ} {a b : Point τ}

theorem Done.marked (s : DataOK X B p f A u) (ok : a.Ok X) (safe : b.Ok X)
    (ab : a.val X ≤ b.val X) (bb : b.val X ≤ B) :
    match extract a b u.mask with
    | none => ∀ x, a.val X ≤ x → x ≤ b.val X → Clean p f x
    | some y => y.last.Real X ∧ ∃ x, a.val X ≤ x ∧ x ≤ b.val X ∧
        y.val X = scan p x ∧ 0 < (scan p x).count ∧ (scan p x).last ∈ imageOf p A := by
  obtain ⟨M, valid, labels⟩ := s.mask
  have found := valid.extract_ok ok safe (Nat.zero_le _) ab (by omega)
  cases h : extract a b u.mask <;> rw [h, Hit] at found
  case none =>
    intro x ax xb
    have label := labels x (Nat.zero_le _) (by omega)
    rw [found x ax (by omega)] at label
    exact label
  case some y =>
    obtain ⟨good, x, ax, xb, eq⟩ := found
    have label := labels x (Nat.zero_le _) (by omega)
    rw [eq, Label] at label
    exact ⟨good.2, x, ax, by omega, label.1, label.1 ▸ label.2⟩

theorem Pair.through (s : Pair X B C l r f L R u v)
    (ok : a.Ok X) (ab : a.val X ≤ B) :
    Represents X a ((v.full.read (u.full.read a).last).add (u.full.read a).count)
      (scan (l ++ r) (a.val X)) := by
  have i := s.left.index.look ok ab
  have j := s.right.index.look i.ok (by
    rw [i.last]; exact scan_last_le s.le (Nat.le_trans ab s.bc))
  rw [scan_append]
  rw [← i.last]
  exact i.add j

theorem Pair.evidence (j : Pair X B C l r f L R u v)
    (sub : L ++ R ⊆ A) (oa : a.Ok X) (ob : b.Ok X) (ab : a.val X ≤ b.val X)
    (bb : b.val X ≤ B) (lc : (scan l (a.val X)).count = (scan l (b.val X)).count)
    (rc : (scan r (scan l (a.val X)).last).count = (scan r (scan l (b.val X)).last).count) :
    Evidence X (l ++ r) f A (a.val X) (b.val X)
      (probe u v a b (u.full.read a).last (u.full.read b).last) := by
  have zm := (j.rl.between ab bb lc ab (Nat.le_refl _)).2.1
  have zc := scan_last_le j.le (Nat.le_trans bb j.bc)
  have lifted : imageOf (l ++ r) (L ++ R) ⊆ imageOf (l ++ r) A := List.map_subset _ sub
  have left := j.left.marked oa ob ab bb
  unfold probe
  cases h : extract a b u.mask <;> rw [h] at left
  case some y =>
    obtain ⟨real, x, ax, xb, eq, pos, mem⟩ := left
    obtain ⟨cc, lo, hi⟩ := j.rl.between ab bb lc ax xb
    have bound := j.rr.between zm zc rc lo hi
    have vl : y.last.val X = (scan l x).last := congrArg Out.last eq
    have toR := j.right.index.look real.low.ok (by omega)
    have value := toR.last
    rw [vl] at value
    rw [Evidence, value, scan_append, scan_append]
    exact ⟨toR.asReal real, by simp only [Out.add]; omega,
      lifted (image_left mem r R), bound.2⟩
  case none =>
    have i := j.left.index.look oa (Nat.le_trans ab bb)
    have k := j.left.index.look ob bb
    have right := j.right.marked i.ok k.ok (by rw [i.last,k.last]; exact zm)
      (by rw [k.last]; exact zc)
    cases e : extract (u.full.read a).last (u.full.read b).last v.mask <;> rw [e] at right
    case some y =>
      obtain ⟨real, z, lo, hi, eq, pos, mem⟩ := right
      rw [i.last] at lo
      rw [k.last] at hi
      have bound := j.rr.between zm zc rc lo hi
      have vl : y.last.val X = (scan r z).last := congrArg Out.last eq
      simp only [Option.map, Evidence, vl, scan_append, Out.add]
      exact ⟨real, by omega, lifted (image_right mem L j.le j.rd), bound.2⟩
    case none =>
      intro x ax xb
      have bound := j.rl.between ab bb lc ax xb
      exact (left x ax xb).join (right _ (by rw [i.last]; exact bound.2.1)
        (by rw [k.last]; exact bound.2.2))

end Interval.Direct
