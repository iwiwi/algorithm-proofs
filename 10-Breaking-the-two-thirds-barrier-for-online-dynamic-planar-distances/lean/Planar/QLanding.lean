module
public import Planar.QPoint

@[expose] public section

namespace Planar.QMinimum.Tree
open Planar.QBisect Planar.Credit

def beforeRow (t : Tree) (i k : Nat) : Bool :=
  match t.pick k with
  | none => false
  | some j => decide (j < i)

def beginAt (t : Tree) (m i : Nat) := (find (t.beforeRow (i+1)) m).1
def endAt (t : Tree) (m i : Nat) := (find (t.beforeRow i) m).1
def winner (t : Tree) (m i k : Nat) := t.beginAt m i ≤ k ∧ k < t.endAt m i

variable {d e : Score} {t s : Tree} {n m k i j a b h : Nat}

theorem beforeRow_iff (eq : t.pick k = some j) : t.beforeRow i k = true ↔ j < i := by
  simp [beforeRow,eq]

theorem Built.threshold (u : Built d m t 0 n) (M : Monge d n m) (i : Nat) :
    Split (t.beforeRow i) 0 m (m.log2+1) (find (t.beforeRow i) m) := by
  apply found
  intro k l _ lt cap pk
  have w := u.sound k (by omega)
  cases e : t.pick k with
  | none => simp [beforeRow,e] at pk
  | some j =>
    have q := (beforeRow_iff e).mp pk
    rw [e] at w
    obtain ⟨f,g,b⟩ := (u.sound l cap).get w.1
    exact (beforeRow_iff g).mpr (Nat.lt_of_le_of_lt
      (Win.reverse w b M (u.range.small (Nat.le_refl _)) lt cap) q)

theorem Built.found_row (u : Built d m t 0 n) (M : Monge d n m) (c : k < m) :
    t.winner m i k ↔ t.pick k = some i := by
  unfold winner beginAt endAt
  rw [←(u.threshold M (i+1)).cut k (Nat.zero_le _) c,←Nat.not_le,
    ←(u.threshold M i).cut k (Nat.zero_le _) c]
  cases e : t.pick k with
  | none => simp [beforeRow,e]
  | some j => rw [beforeRow_iff e,beforeRow_iff e,Option.some.injEq];omega

theorem Built.ordered (u : Built d m t 0 n) (M : Monge d n m) (i : Nat) :
    t.beginAt m i ≤ t.endAt m i ∧ t.endAt m i ≤ m := by
  have a := u.threshold M (i+1)
  have b := u.threshold M i
  refine ⟨?_,b.high⟩
  unfold beginAt endAt
  by_cases c : (find (t.beforeRow i) m).1 < m
  · have g := (b.cut _ (Nat.zero_le _) c).mpr (Nat.le_refl _)
    apply (a.cut _ (Nat.zero_le _) c).mp
    unfold beforeRow at g ⊢
    split at g <;> simp_all <;> omega
  · have := a.high;omega

theorem Edit.present (q : Edit e m i true a b t s) : s.rows i :=
  (q.2 i).mpr (.inl ⟨rfl,rfl⟩)

theorem Edit.kept (q : Edit e m i true a b t s) (r : t.rows j) : s.rows j := by
  by_cases h : j = i
  · exact h ▸ q.present
  · exact (q.2 j).mpr (.inr ⟨h,r⟩)

theorem Edit.outside (q : Edit e m i true 0 n t s) (u : Built d m t 0 n)
    (M : Monge e n m) (c : k < m) (fresh : ¬t.rows i) (same : Apart d e i m)
    (b : ¬s.winner m i k) : s.pick k = t.pick k := by
  have old := (u.sound.transfer (e:=e) fun j v =>
    same _ (fun eq => by subst j;contradiction)) k c
  obtain ⟨j,g,f⟩ := (q.1.sound k c).get q.present
  have ne : j ≠ i := by intro w;subst j;exact b ((q.1.found_row M c).mpr g)
  have trow := ((q.2 j).mp f.1).resolve_left (fun a => ne a.1)
  have z : Win e t.rows k j := ⟨trow.2,fun l r => f.2 l (q.kept r)⟩
  rw [g]
  exact Min.unique (x:=some j) z old

def cutCost (t : Tree) (m i : Nat) :=
  total (fun k => (route t k).length+1) (find (t.beforeRow i) m).2

theorem Built.cut_bound (u : Built d m t 0 n) (M : Monge d n m) (i : Nat)
    (size : n ≤ 2^h) : t.cutCost m i ≤ (m.log2+1)*(h+1) := by
  have y := u.tall (h:=h) (by omega)
  have q := total_le (find (t.beforeRow i) m).2 (fun k => (route t k).length+1) (fun _ => h+1)
    (fun k _ => Nat.succ_le_succ (Nat.le_trans (route_len t k) y))
  rw [total_const,Nat.mul_comm] at q
  exact Nat.le_trans q (Nat.mul_le_mul_right _ (u.threshold M i).len)

end Planar.QMinimum.Tree
