module

public import Diameter.FanStrip

@[expose] public section

namespace Diameter.Fan.Proper

open Planar.QCircuit Strip

variable {V D B F : Type} {A : Layout V D} {face : D → F} {out : F}
  {m : Nat} {t : Strip D B m} {d : D}
  (p : Proper t A face out)

include p

theorem finds (x : B) : t.hit (t.edge x) = some x := (p.key ..).mpr rfl

theorem border (x : B) : face (t.edge x) = out := (p.rim ..).mpr ⟨_,p.finds x⟩

theorem internal (d : D) : t.hit d = none ↔ face d ≠ out := by
  simp [p.rim,Option.not_isSome_iff_eq_none.symm,Option.isSome_iff_exists]

variable (ok : A.Valid face)
include ok

theorem reverse (i : Arc D B m) : t.rev A (t.rev A i) = i := by
  cases i with
  | old d => simp [Strip.rev,ok.dual]
  | mid x =>
    cases h : t.turn x with
    | none => simp [Strip.rev,below,p.inv.left,h]
    | some i => simp [Strip.rev,h,(p.boundary _ _ h).1]
  | up x =>
    cases h : t.turn (t.back x) with
    | none => simp [Strip.rev,below,h,p.inv.right]
    | some i => simp [Strip.rev,below,h,(p.boundary _ _ h).1,p.inv.right]
  | cross i => simp [Strip.rev,p.endAt]
  | down i => simp [Strip.rev,below,p.inv.left,p.endAt]
  | _ => rfl

omit p in
theorem distinct (i : Arc D B m) : t.rev A i ≠ i := by
  cases i with
  | old d => simp [Strip.rev,ok.different]
  | mid x => rw [Strip.rev];split <;> simp
  | up x => rw [Strip.rev,below];split <;> simp
  | _ => simp [Strip.rev]

theorem next_eq : (t.map A).next = t.advance A := by
  funext i
  change t.advance A (t.rev A (t.rev A i)) = _
  rw [p.reverse ok]

theorem ends (i : Arc D B m) : t.head A (t.rev A i) = t.head A (t.advance A i) := by
  cases i with
  | old d =>
    cases e : t.hit d with
    | some x =>
      obtain rfl := (p.key ..).mp e
      simp only [Strip.rev,advance,e,head,←p.next,Layout.next_vertex ok,Layout.End]
    | none => simp [Strip.rev,advance,e,head,Layout.next_vertex ok,Layout.End]
  | mid x =>
    cases h : t.turn x with
    | none => simp [Strip.rev,advance,h,head,p.same _ h]
    | some i => simp [Strip.rev,advance,h,head,(p.boundary _ _ h).2.1]
  | up x =>
    cases h : t.turn (t.back x) with
    | none => simp [Strip.rev,advance,below,h,head,p.inv.right]
    | some i => simp [Strip.rev,advance,below,h,head,(p.boundary _ _ h).1,p.inv.right]
  | down i => exact congrArg Sum.inr (p.boundary _ _ (p.endAt i)).2.2
  | _ => rfl

theorem fixed (i : Arc D B m) : (t.map A).vertex ((t.map A).rot i) = (t.map A).vertex i := by
  change t.head A (t.advance A (t.rev A i)) = t.head A i
  rw [←p.ends ok,p.reverse ok]

omit p in
theorem full (v : Node V m) : ∃ i, (t.map A).vertex i = v := by
  cases v with
  | inl x =>
    obtain ⟨d,rfl⟩ := ok.stars.full x
    exact ⟨.old d,rfl⟩
  | inr i => exact ⟨.rim i,rfl⟩

theorem keep (i : Arc D B m) :
    t.label face out (t.advance A i) = t.label face out i := by
  cases i with
  | old d =>
    cases h : t.hit d with
    | none =>
      have ne := (p.internal _).mp h
      have q := (p.internal (A.next d)).mpr (by rwa [ok.regions.fixed])
      simp [label,advance,h,q,ok.regions.fixed]
    | some x => simp [label,advance,h]
  | up x => simp [advance,label,p.finds]
  | _ => rfl

end Diameter.Fan.Proper
