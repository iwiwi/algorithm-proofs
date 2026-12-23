module

public import Diameter.StripSafe

@[expose] public section

/-!
# Exact scores at the ordinary vertices of the disk
-/

namespace Diameter.Fan

open Planar.QCircuit Multiple

variable {V D B F : Type} {A : Layout V D} {face : D → F} {out : F}
  {m : Nat} {t : Strip D B m} {E : Int} {w : D → Int} {v : B → Option Int}
  {a : Int} {x y : V} {i : Fin m}

abbrev net (A : Layout V D) (t : Strip D B m) (w : D → Int) (E : Int) (v : B → Option Int) :=
  network (t.map A) (price A t w E v)

theorem plain {d : Arc D B m} {x : V} (pos : 0 < E)
    (lt : price A t w E v d < E) (eq : (t.map A).End d = .inl x) : ∃ e, d = .old e := by
  rcases short_edge pos d lt with h|⟨y,_,r,_⟩
  · exact h
  change t.head A (t.rev A d) = .inl x at eq
  rw [r] at eq
  contradiction

variable (p : Proper t A face out)
  (u : Layers.Safe (t.map A) m (site m p.pos) inner (entry m p.pos) E (price A t w E v))
include u

theorem only_old {a : Int} {s z : Node V m} (q : Walk (net A t w E v) s z a)
    (lt : a < E) (ex : s = .inl x) (ey : z = .inl y) : Walk (network A w) x y a := by
  induction q generalizing x with
  | nil =>
    obtain rfl := Sum.inl.inj (ex.symm.trans ey)
    exact .nil _
  | @step _ _ _ _ b e q ih =>
    obtain ⟨d,rfl,rfl,rfl⟩ := e
    have h := u.nonnegative q
    have k := u.nonneg d
    have l : price A t w E v d < E := by omega
    obtain ⟨d,rfl⟩ := plain u.pos l ex
    obtain rfl : A.End d = x := Sum.inl.inj ex
    exact .step ⟨d,rfl,rfl,rfl⟩ (ih (by omega) rfl ey)

theorem first_spoke {s z : Node V m} (q : Walk (net A t w E v) s z a)
    (lt : a < E) (ex : s = .inr i) (ey : z = .inl y) :
    ∃ x c d, t.owner x = i ∧ v x = some c ∧
      Walk (network A w) (location A t x) y d ∧ a = c+d := by
  cases q with
  | nil => rw [ex] at ey; contradiction
  | @step _ _ _ _ b e q =>
    obtain ⟨d,rfl,rfl,rfl⟩ := e
    have h := u.nonnegative q
    have k := u.nonneg d
    have l : price A t w E v d < E := by omega
    rcases short_edge u.pos d l with ⟨d,rfl⟩|⟨x,c,r,val,eq⟩
    · contradiction
    change t.head A (t.rev A d) = .inr i at ex
    rw [r] at ex
    have same : d = t.below x := by
      cases d with
      | mid j =>
        rw [Strip.rev] at r
        split at r
        next z =>
          obtain rfl := Arc.up.inj r
          simp [Strip.below,p.inv.left,z]
        contradiction
      | down j =>
        obtain rfl := Arc.up.inj r
        simp [Strip.below,p.inv.left,p.endAt]
      | up x =>
        rw [Strip.rev,Strip.below] at r
        split at r <;> contradiction
      | _ => contradiction
    have start : (t.map A).vertex d = .inl (location A t x) := same ▸ endsAt p x
    exact ⟨x,c,b,Sum.inr.inj ex,val,only_old p u q (by omega) start ey,by rw [eq]⟩

structure Score (A : Layout V D) (t : Strip D B m)
    (w : D → Int) (v : B → Option Int) (i : Fin m) (y : V) (a : Int) : Prop where
  hit : ∃ x c d, t.owner x = i ∧ v x = some c ∧
    Shortest (network A w) (location A t x) y d ∧ a = c+d
  le : ∀ x c d, t.owner x = i → v x = some c →
    Walk (network A w) (location A t x) y d → a ≤ c+d

theorem score (j : Nat) (hj : j < m)
    (q : Shortest (net A t w E v) (site m p.pos j) (.inl y) a) :
    Score A t w v (point p.pos j) y a := by
  have le (x c d) (o : t.owner x = point p.pos j) (l : v x = some c)
      (r : Walk (network A w) (location A t x) y d) : a ≤ c+d := by
    have e := direct p w E v x l
    rw [o] at e
    exact q.2 _ (.step e (staying _ _ _ r))
  refine ⟨?_,le⟩
  obtain ⟨_,s,r⟩ := u.close j hj (.inl y) rfl
  obtain ⟨x,c,d,o,l,r,e⟩ := first_spoke p u q.1 (Int.lt_of_le_of_lt (q.2 _ r) s) rfl rfl
  exact ⟨x,c,d,o,l,⟨r,fun b h => by have := le x c b o l h; omega⟩,e⟩

end Diameter.Fan
