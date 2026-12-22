module
public import Reach.StemRun

@[expose] public section

/-! A batched circular successor operation on independent groups. Repeated occurrences of a record do not change the successor. -/
namespace Reach.Circles
open Alg Word
variable {X Y I : Type} {Γ : Env I} {r : Nat} {k : Y → Nat} {f : Y → X}

abbrev Row (X : Type) := Nat × Nat × X
abbrev Tables (X : Type) := Tree (Row X) × Tree (Row X)

def groupEq (x y : Row X) := x.1 = y.1
def later (x y : Row X) := groupEq x y ∧ x.2.1 < y.2.1
def key (a : Row X) := a.2.1

variable [Store X]
def eqIndex (X : Type) [Store X] : Covers (@groupEq X) :=
  cover_eq (a:=Prod.fst) (b:=Prod.fst) (fun q => q.first) (fun q => q.first)

theorem common (X : Type) [Store X] : Indexable (@groupEq X) :=
  ⟨eqIndex X⟩

def gtIndex (X : Type) [Store X] : Covers (@later X) :=
  (eqIndex X).both (cover_lt (a:=key) (b:=key) (fun q => q.second.first)
    (fun q => q.second.first))

theorem strict (X : Type) [Store X] : Indexable (@later X) :=
  ⟨gtIndex X⟩

noncomputable section
def build (L : List (Row X)) : Tables X :=
  (Range.index (eqIndex X) false key L,Range.index (gtIndex X) false key L)

def query (T : Tables X) (x : Row X) :=
  ((Range.seek (gtIndex X) false key T.2 x).getD
    ((Range.seek (eqIndex X) false key T.1 x).getD x)).2.2

def fiber (L : List (Row X)) (r : Nat) (k : Y → Nat) (f : Y → X) :=
  ∀ z, z ∈ L ∧ z.1 = r ↔ ∃ y, (r,k y,f y) = z

theorem next {L : List (Row X)} (h : fiber L r k f) (a : Y) :
    ∃ b, query (build L) (r,k a,f a) = f b ∧ Chords.Next k a b := by
  let u := (r,k a,f a)
  have m (x : Y) := ((h _).mpr ⟨x,rfl⟩).1
  have t := Range.selected (gtIndex X) false key L u
  change ∃ b, ((Range.select (gtIndex X) false key L u).getD
    ((Range.select (eqIndex X) false key L u).getD u)).2.2 = _ ∧ _
  cases e : Range.select (gtIndex X) false key L u with
  | some z =>
    rw [e] at t
    obtain ⟨⟨p,d⟩,q⟩ := t
    obtain ⟨b,rfl⟩ := (h _).mp ⟨p,d.1.symm⟩
    exact ⟨b,rfl,.inl ⟨d.2,fun x l => q _ ⟨m x,rfl,l⟩⟩⟩
  | none =>
    rw [e] at t
    obtain ⟨z,q,⟨p,d⟩,s⟩ :=
      (Range.selected (eqIndex X) false key L u).witness ⟨m a,rfl⟩
    obtain ⟨b,rfl⟩ := (h _).mp ⟨p,d.symm⟩
    rw [q]
    exact ⟨b,rfl,.inr ⟨fun x => Nat.le_of_not_gt fun l => t _ ⟨m x,rfl,l⟩,
      fun x => s _ ⟨m x,rfl⟩⟩⟩

end

end Reach.Circles
