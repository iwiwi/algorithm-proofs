module

public import Diameter.StripCost

@[expose] public section

namespace Diameter.Fan

open Planar.QCircuit Multiple Polygon

variable {V D B F : Type} {A : Layout V D} {face : D → F} {out : F}
  {m b n h f P : Nat} {t : Strip D B m} {E : Int} {w : D → Int} {v u : B → Option Int}
  {a : Int} {x y : V}

theorem staying (t : Strip D B m) (E : Int) (v : B → Option Int)
    (p : Walk (network A w) x y a) :
    Walk (network (t.map A) (price A t w E v)) (.inl x) (.inl y) a := by
  induction p with
  | nil => exact .nil _
  | step e _ ih =>
    obtain ⟨d,rfl,rfl,rfl⟩ := e
    exact .step ⟨.old d,rfl,rfl,rfl⟩ ih

theorem previous (pos : 0 < m) (i : Nat) (hi : i < m) :
    prior (point pos i) = point pos (prev m i) := by
  apply Fin.ext
  rw [point_ok _ _ (prev_lt hi)]
  exact congrArg (prev m) (point_ok _ _ hi)

theorem formed (p : Proper t A face out) (pos : 0 < E) :
    Layers.Ring (t.map A) m (site m p.pos) inner (entry m p.pos) E := by
  refine ⟨pos,?_,?_,?_⟩
  · intro i j hi hj eq
    have r := congrArg Fin.val (Sum.inr.inj eq)
    rwa [point_ok _ _ hi,point_ok _ _ hj] at r
  · rintro (x|i)
    · simp [inner,site]
    exact ⟨fun _ => ⟨i,i.isLt,congrArg Sum.inr (Fin.ext (point_ok _ _ i.isLt).symm)⟩,
      fun _ => rfl⟩
  intro i hi
  exact ⟨congrArg Sum.inr (step_prior (point p.pos i)),congrArg Sum.inr (previous p.pos i hi)⟩

theorem incoming (pos : 0 < E) (p : Proper t A face out)
    (i : Nat) (d : Arc D B m) (hit : (t.map A).vertex d = site m p.pos i) :
    d = (t.map A).rev (entry m p.pos i) ∨ E * m ≤ price A t w E v d := by
  have q := (high_le m pos).2
  cases d with
  | up x =>
    right
    change E * m ≤ spoke E v (t.below x)
    unfold Strip.below
    split <;> exact q
  | cross i => exact .inr q
  | rim i => exact .inr q
  | forward j =>
    have r : step j = point p.pos i := Sum.inr.inj hit
    left
    exact congrArg Arc.forward (show j = prior (point p.pos i) by rw [←r,prior_step])
  | _ => contradiction

structure Cheap (t : Strip D B m) (n P : Nat) (E : Int) (v : B → Option Int) : Prop where
  pos : 0 < E
  nonneg : ∀ x c, v x = some c → 0 ≤ c
  close : ∀ i, ∃ x c, t.owner x = i ∧ v x = some c ∧ c + (n*P : Nat) < E

theorem safe (p : Proper t A face out) (ok : A.Valid face) (I : Index V n)
    (lo : ∀ d, 0 ≤ w d) (hi : ∀ d, w d ≤ (P : Int)) (a : Cheap t n P E v) :
    Layers.Safe (t.map A) m (site m p.pos) inner (entry m p.pos) E (price A t w E v) := by
  refine ⟨formed p a.pos,cost_nonnegative a.pos lo a.nonneg,fun _ _ => rfl,
    fun i _ => incoming a.pos p i,?_⟩
  rintro i _ (y|j) hit
  · obtain ⟨x,c,own,val,lt⟩ := a.close (point p.pos i)
    obtain ⟨d,q⟩ := reachable ok w (location A t x) y
    obtain ⟨r,q,le⟩ := q.bounded I (M:=P) (by rintro _ _ _ ⟨d,_,_,rfl⟩;exact hi d)
    have e := direct p w E v x val
    rw [own] at e
    exact ⟨_,show c+r < E by omega,.step e (staying _ _ _ q)⟩
  contradiction

theorem shift {i : Fin m} {Δ : Int} (pos : 0 < E)
    (change : ∀ x, t.owner x = i → v x = (u x).map (·+Δ)) :
    Layers.Shift (t.map A) inner E (.inr i) (price A t w E u) (price A t w E v) Δ := by
  constructor
  · intro d left right
    cases d with
    | old => rfl
    | mid x =>
      change inner (t.head A (t.rev A (.mid x))) = true at left
      rw [Strip.rev] at left
      split at left <;> contradiction
    | _ => contradiction
  intro d tail head small
  have short : ∃ x, t.rev A d = .up x := by
    rcases small with lt|lt
    · rcases short_edge pos d lt with ⟨y,rfl⟩|⟨x,_,h,_⟩
      · contradiction
      exact ⟨x,h⟩
    rcases short_edge pos d lt with ⟨y,rfl⟩|⟨x,_,h,_⟩
    · contradiction
    exact ⟨x,h⟩
  obtain ⟨x,eq⟩ := short
  change t.head A (t.rev A d) = .inr i at tail
  rw [eq] at tail
  have move := change x (Sum.inr.inj tail)
  have e (q : B → Option Int) : price A t w E q d = (q x).getD (high m E) := by
    have h : price A t w E q d = spoke E q (t.rev A d) := by
      cases d <;> first | rfl | contradiction
    rw [h,eq];rfl
  rw [e,e,move]
  rw [e,e,move] at small
  cases h : u x with
  | some c => rfl
  | none =>
    rw [h] at small
    have := (high_le m pos).1
    exact ((Int.not_lt.mpr this) (small.elim id id)).elim

end Diameter.Fan
