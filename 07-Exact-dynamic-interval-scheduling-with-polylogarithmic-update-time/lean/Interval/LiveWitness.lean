module

public import Interval.LiveQuery

@[expose] public section

namespace Interval.Live
open Direct
open Retention Fast
variable {τ : Domain}

structure Face (τ : Domain) where
  table : Direct.Table τ
  starts : Locator τ
  ends : Locator τ
deriving Inhabited

structure Ready (X : Times τ) (B : Nat) (p : Pool) (f : Fresh) (A : List Nat)
    (u : Face τ) : Prop where
  full : Full X B p u.table.full
  mask : ∃ M, Rope.Shows X M 0 (B+1) u.table.mask ∧ ValidMask B p f A M
  starts : Locator.Holds X false p u.starts
  ends : Locator.Holds X true (batchOf f p) u.ends
  owned : ∀ i ∈ p, f i = true → i.r ∈ A
  ord : Sorted p
  lo : Starts B p

def Face.read (u : Face τ) := get u.table.full u.starts
def Face.seek (u : Face τ) := search u.table.full u.starts

variable {X : Times τ} {a b z w : Point τ} {B C : Nat}
  {l r p : Pool} {f : Fresh} {A L R : List Nat} {u v : Face τ}

theorem Ready.reg (h : Ready X B p f A u) : Regular (scan p) B := regular_scan h.ord h.lo

theorem Ready.read (h : Ready X B p f A u) (ok : a.Ok X) (ab : a.val X ≤ B) :
    Direct.Represents X a (u.read a) (scan p (a.val X)) := h.full.get_ok h.starts ok ab

theorem Ready.seek (h : Ready X B p f A u) {i j : Nat} (jb : j ≤ B) :
    First X (scan p) i j u.seek := h.full.first h.starts h.ord h.reg jb

theorem clipped (p : Pool) (f : Fresh) (lo hi : Nat) (ord : Sorted p) :
    (Locator.first true (batchOf f p) lo).filter (fun k => decide (k ≤ hi)) =
      finishTest p f lo hi := by
  induction p with
  | nil => rfl
  | cons i p ih =>
    obtain ⟨le,tail⟩ := List.pairwise_cons.mp ord
    specialize ih tail
    by_cases y : f i = true
    · by_cases a : lo ≤ i.r
      · by_cases b : i.r ≤ hi
        · simp [batchOf,Locator.first,Locator.key,finishTest,y,a,b]
        · have miss : (p.find? fun j => f j && decide (lo ≤ j.r) &&
              decide (j.r ≤ hi)) = none := by
            apply List.find?_eq_none.mpr
            intro j m
            have := le j m
            simp [show ¬ j.r ≤ hi by omega]
          simp [batchOf,Locator.first,Locator.key,finishTest,y,a,b,miss,Nat.lt_of_not_ge b]
      · simpa [batchOf,Locator.first,Locator.key,finishTest,y,a] using! ih
    · simpa [batchOf,Locator.first,Locator.key,finishTest,y] using! ih

def Face.oneProbe (u : Face τ) (z w : Point τ) : Option (Point τ) :=
  (u.ends.find z).1.filter (fun k => !(w.lt k))

theorem Ready.oneProbe (h : Ready X B p f A u) (oz : z.Ok X) (ow : w.Ok X) :
    Locator.Matches X (finishTest p f (z.val X) (w.val X)) (u.oneProbe z w) := by
  have ⟨eq,real⟩ := h.ends.find_ok oz
  rw [← clipped p f _ _ h.ord,← eq,Face.oneProbe]
  cases e : (u.ends.find z).1 with
  | none => simp [Locator.Matches]
  | some k =>
    rw [e] at real
    have rk := real k rfl
    by_cases lt : w.val X < k.val X
    · have yes := (Point.lt_iff ow rk.low.ok).mpr lt
      simp [Locator.Matches,Option.filter,yes,Nat.not_le.mpr lt]
    · have no := mt (Point.lt_iff ow rk.low.ok).mp lt
      simp [Locator.Matches,Option.filter,no,Nat.le_of_not_gt lt,rk]

def Face.ask (u : Face τ) (a b : Point τ) (i j : Value τ) : Option (Point τ) :=
  if i.count = 0 then none
  else if i.count = 1 then u.oneProbe i.last j.last
  else (Rope.extract a b u.table.mask).map Value.last

theorem Ready.witness (h : Ready X B p f A u) (oa : a.Ok X) (ob : b.Ok X)
    (ab : a.val X ≤ b.val X) (bb : b.val X ≤ B)
    (eq : (scan p (a.val X)).count = (scan p (b.val X)).count) :
    Direct.Evidence X p f A (a.val X) (b.val X) (u.ask a b (u.read a) (u.read b)) := by
  have i := h.read oa (Nat.le_trans ab bb)
  have j := h.read ob bb
  unfold Face.ask
  rw [i.count]
  split
  · exact zero_test (A:=A) (f:=f) h.reg ab bb eq (by assumption)
  split
  next one =>
    have ⟨e,real⟩ := h.oneProbe i.ok j.ok
    rw [i.last,j.last] at e
    have got := one_test h.ord h.lo h.owned ab bb eq one
    rw [← e] at got
    cases k : u.oneProbe (u.read a).last (u.read b).last <;> rw [k] at got real
    · exact got
    · exact ⟨real _ rfl,got⟩
  obtain ⟨M, shows, valid⟩ := h.mask
  have found := shows.extract_ok oa ob (Nat.zero_le _) ab (by omega)
  cases k : Rope.extract a b u.table.mask <;> rw [k, Rope.Hit] at found
  case none =>
    exact high_miss h.reg valid ab bb eq (by omega) (fun x ax xb => found x ax (by omega))
  case some y =>
    obtain ⟨good,x,ax,xb,hit⟩ := found
    exact ⟨good.2,high_hit h.reg valid ab bb eq ax (by omega) hit⟩


structure Pair (X : Times τ) (B C : Nat) (l r : Pool) (f : Fresh)
    (L R : List Nat) (u v : Face τ) : Prop where
  bc : B ≤ C
  le : Ends C l
  rd : ∀ z ∈ R, C ≤ z
  rl : Regular (scan l) B
  rr : Regular (scan r) C
  rp : Regular (scan (l ++ r)) B
  left : Ready X B l f L u
  right : Ready X C r f R v

def probe (u v : Face τ) (a b : Point τ) : Option (Point τ) :=
  let i := u.read a
  let j := u.read b
  match u.ask a b i j with
  | some y => some (v.read y).last
  | none => v.ask i.last j.last (v.read i.last) (v.read j.last)

theorem Pair.through (s : Pair X B C l r f L R u v)
    (ok : a.Ok X) (ab : a.val X ≤ B) :
    Direct.Represents X a ((v.read (u.read a).last).add (u.read a).count)
      (scan (l ++ r) (a.val X)) := by
  have i := s.left.read ok ab
  have j := s.right.read i.ok (by
    rw [i.last]; exact scan_last_le s.le (Nat.le_trans ab s.bc))
  rw [scan_append]
  rw [← i.last]
  exact i.add j

theorem Pair.evidence (j : Pair X B C l r f L R u v)
    (sub : L ++ R ⊆ A) (oa : a.Ok X) (ob : b.Ok X) (ab : a.val X ≤ b.val X)
    (bb : b.val X ≤ B) (lc : (scan l (a.val X)).count = (scan l (b.val X)).count)
    (rc : (scan r (scan l (a.val X)).last).count = (scan r (scan l (b.val X)).last).count) :
    Direct.Evidence X (l ++ r) f A (a.val X) (b.val X)
      (probe u v a b) := by
  have zm := (j.rl.between ab bb lc ab (Nat.le_refl _)).2.1
  have zc := scan_last_le j.le (Nat.le_trans bb j.bc)
  have lifted : imageOf (l ++ r) (L ++ R) ⊆ imageOf (l ++ r) A := List.map_subset _ sub
  have left := j.left.witness oa ob ab bb lc
  simp only [probe]
  cases h : u.ask a b (u.read a) (u.read b) <;> rw [h] at left
  case some y =>
    obtain ⟨real,pos,mem,lo,hi⟩ := left
    have bound := j.rr.between zm zc rc lo hi
    have toR := j.right.read real.low.ok (Nat.le_trans hi zc)
    simp only [Direct.Evidence,toR.last,scan_append,Out.add]
    exact ⟨toR.asReal real,by omega,lifted (image_left mem r R),bound.2⟩
  case none =>
    have i := j.left.read oa (Nat.le_trans ab bb)
    have k := j.left.read ob bb
    have right := j.right.witness i.ok k.ok (by rw [i.last,k.last]; exact zm)
      (by rw [k.last]; exact zc) (by rw [i.last,k.last]; exact rc)
    rw [i.last,k.last] at right
    cases e : v.ask (u.read a).last (u.read b).last (v.read (u.read a).last)
      (v.read (u.read b).last) <;> rw [e] at right
    case some y =>
      obtain ⟨real,pos,mem,lo,hi⟩ := right
      simp only [Direct.Evidence,scan_append,Out.add]
      exact ⟨real,by omega,lifted (image_right mem L j.le j.rd),lo,hi⟩
    case none =>
      intro x ax xb
      have bound := j.rl.between ab bb lc ax xb
      exact (left _ ax xb).join (right _ bound.2.1 bound.2.2)

end Interval.Live
