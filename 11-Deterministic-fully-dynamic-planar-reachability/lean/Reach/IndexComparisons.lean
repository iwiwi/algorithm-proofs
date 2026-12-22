module
public import Reach.PredicateCover

@[expose] public section

/-! Equality, numerical comparisons and local tests have uniform sparse covers. Predicates compose without computing any rectangle intersections explicitly. -/
namespace Reach.Alg
open Word
variable {I J K X Y Z : Type} {n c d i j k l x y z t : Nat}
variable {Γ : Env I} {Δ : Env J} {Ω : Env K}
variable [Store X] [Store Y] [Store Z] {f : I → X} {g : I → Y} {r : I → Z}
  {a b m : I → Nat}

open Compare

def coverEqual : Covers (fun x y : Nat => x = y) := by
  have t : Sparse (fun i : Nat => [i]) := fun q => single q
  exact ⟨fun i => [i],fun i => [i],t,t,by simp⟩

theorem indexed_eq : Indexable (fun x y : Nat => x = y) :=
  ⟨coverEqual⟩

def tokens (L : List Port) := L.map (fun z => pair z.1 z.2)

theorem token_sparse {u : Nat → List Port} (h : Sparse u) :
    Sparse (fun x => tokens (u x)) := by
  intro I Γ x q
  exact (h q).map (m:=fun _ z => pair z.1 z.2) (fun _ _ _ _ _ v => v.first.code v.second)

theorem token_eq {z w : Port} (e : pair z.1 z.2 = pair w.1 w.2) : z = w :=
  Prod.ext (pair_inj e).1 (pair_inj e).2

theorem token_mem {L : List Port} {i : Nat} : i ∈ tokens L ↔ ∃ z ∈ L, pair z.1 z.2 = i :=
  List.mem_map

theorem token_lt (x y : Nat) :
    x < y ↔ ∃ i, i ∈ tokens (low 0 x) ∧ i ∈ tokens (high 0 y) := by
  constructor
  · intro p
    obtain ⟨z,v,w⟩ := joint_exists 0 p
    exact ⟨_,token_mem.mpr ⟨_,v,rfl⟩,token_mem.mpr ⟨_,w,rfl⟩⟩
  rintro ⟨i,v,w⟩
  obtain ⟨z,u,rfl⟩ := token_mem.mp v
  obtain ⟨t,r,h⟩ := token_mem.mp w
  have e := token_eq (z:=t) (w:=z) h
  subst t; exact joint_order ⟨u,r⟩

def coverLess : Covers (fun x y : Nat => x < y) :=
  ⟨fun x => tokens (low 0 x),fun y => tokens (high 0 y),token_sparse ports_low,
    token_sparse ports_high,token_lt⟩

theorem indexed_lt : Indexable (fun x y : Nat => x < y) :=
  ⟨coverLess⟩

def coverLeq : Covers (fun x y : Nat => x ≤ y) :=
  (coverLess.either coverEqual).iff (by intro _ _; omega)

theorem indexed_le : Indexable (fun x y : Nat => x ≤ y) :=
  ⟨coverLeq⟩

def coverDifferent : Covers (fun x y : Nat => x ≠ y) :=
  (coverLess.either coverLess.flip).iff (by intro _ _; omega)

theorem indexed_ne : Indexable (fun x y : Nat => x ≠ y) :=
  ⟨coverDifferent⟩

def cover_eq {a : X → Nat} {b : Y → Nat} (h : Fast a) (k : Fast b) :
    Covers (fun x y => a x = b y) := coverEqual.pull h k

theorem index_eq {a : X → Nat} {b : Y → Nat} (h : Fast a) (k : Fast b) :
    Indexable (fun x y => a x = b y) :=
  ⟨cover_eq @h @k⟩

def cover_lt {a : X → Nat} {b : Y → Nat} (h : Fast a) (k : Fast b) :
    Covers (fun x y => a x < b y) := coverLess.pull h k

theorem index_lt {a : X → Nat} {b : Y → Nat} (h : Fast a) (k : Fast b) :
    Indexable (fun x y => a x < b y) :=
  ⟨cover_lt @h @k⟩

def cover_le {a : X → Nat} {b : Y → Nat} (h : Fast a) (k : Fast b) :
    Covers (fun x y => a x ≤ b y) := coverLeq.pull h k

theorem index_le {a : X → Nat} {b : Y → Nat} (h : Fast a) (k : Fast b) :
    Indexable (fun x y => a x ≤ b y) :=
  ⟨cover_le @h @k⟩

def cover_ne {a : X → Nat} {b : Y → Nat} (h : Fast a) (k : Fast b) :
    Covers (fun x y => a x ≠ b y) := coverDifferent.pull h k

theorem index_ne {a : X → Nat} {b : Y → Nat} (h : Fast a) (k : Fast b) :
    Indexable (fun x y => a x ≠ b y) :=
  ⟨cover_ne @h @k⟩

def cover_true {f : X → Bool} (h : Fast f) : Covers (fun x (_ : Y) => f x = true) := by
  have k : Fast (fun x => if f x then 1 else 0) := fun u => (h u).eq (fun _ => rfl)
  exact (cover_eq (a:=fun x => if f x then 1 else 0) (b:=fun _ : Y => 1) @k (fun _ => constant _ 1)).iff
    (by intro x y; cases f x <;> simp)

theorem index_true {f : X → Bool} (h : Fast f) : Indexable (fun x (_ : Y) => f x = true) :=
  ⟨cover_true @h⟩

def cover_left {f : X → Prop} [DecidablePred f] (h : Fast (fun x => decide (f x))) :
    Covers (fun x (_ : Y) => f x) :=
  (cover_true (Y:=Y) (f:=fun x => decide (f x)) @h).iff (by intro x y; simp)

theorem index_left {f : X → Prop} [DecidablePred f] (h : Fast (fun x => decide (f x))) :
    Indexable (fun x (_ : Y) => f x) :=
  ⟨cover_left @h⟩

end Reach.Alg
