module

public import Diameter.Rotation.QInverse

@[expose] public section

/- Adapted from the rotation-system library in
   Breaking the Two-Thirds Barrier for Online Dynamic Planar Distances
   (Apache License 2.0). Modified for Lean 4.37 and the module system.
   See NOTICE and LICENSE. -/

/-! Numbering the input faces. No face labels are present on the input tape.
    Compute the minimum dart index along a permutation cycle by doubling.
    An existence proof of a face partition is used only to prove correctness. -/
namespace Planar.QFace
open Planar.Target Planar.QCircuit

variable {D F : Type} {h n : Nat}

def visit (f : D → D) (x : D) : Nat → D
  | 0 => x
  | k+1 => f (visit f x k)

variable {f : D → D} {x y : D}

theorem plus (f : D → D) (x : D) (a b : Nat) :
    visit f x (a+b) = visit f (visit f x a) b := by
  induction b with
  | zero => rfl
  | succ b ih => rw [←Nat.add_assoc,visit,ih,visit]

theorem follows (f : D → D) (x : D) (a : Nat) : Along f x (visit f x a) := by
  induction a with
  | zero => exact .refl
  | succ _ ih => exact .more ih

theorem index_of (p : Along f x y) : ∃ i, visit f x i = y := by
  induction p with
  | refl => exact ⟨0,rfl⟩
  | more _ ih =>
    obtain ⟨i,rfl⟩ := ih
    exact ⟨i+1,rfl⟩

theorem short (I : Index D h) (p : Along f x y) : ∃ i < h, visit f x i = y := by
  obtain ⟨m,hx⟩ := index_of p
  obtain ⟨k,e,low⟩ := least_witness (fun a => visit f x a = y) hx
  have unique : ((List.range (k+1)).map (visit f x)).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ List.pairwise_lt_range
    intro i j _ hj lt eq
    have := List.mem_range.mp hj
    have z : visit f x (i+(k-j)) = y := by
      rw [plus,eq,←plus,show j+(k-j) = k by omega]
      exact e
    have := low _ z
    omega
  have bound := le_subset (ys:=I.list) unique (fun {_} _ => I.all _)
  rw [List.length_map,List.length_range,I.length] at bound
  exact ⟨_,bound,e⟩

/-- One round stores the successor after a block and its least member. -/
structure Entry (D : Type) where
  jump : D
  least : D

def choose (I : Index D h) (a b : D) :=
  if (I.key a).val < (I.key b).val then a else b

def double (I : Index D h) (old : D → Entry D) (d : D) : Entry D :=
  ⟨(old (old d).jump).jump,choose I (old d).least (old (old d).jump).least⟩

def run (I : Index D h) (f : D → D) : Nat → D → Entry D
  | 0 => fun d => ⟨f d,d⟩
  | i+1 => double I (run I f i)

structure Describes (I : Index D h) (f : D → D) (x : D) (a : Nat) (u : Entry D) : Prop where
  after : u.jump = visit f x a
  inside : ∃ i < a, visit f x i = u.least
  minimum : ∀ i, i < a → (I.key u.least).val ≤ (I.key (visit f x i)).val

theorem join (I : Index D h) {a : Nat} {t : D → Entry D}
    (valid : ∀ d, Describes I f d a (t d)) (d : D) :
    Describes I f d (a+a) (double I t d) := by
  have p := valid d
  have q := valid (visit f d a)
  simp only [double,p.after]
  constructor
  · rw [plus,q.after]
  · obtain ⟨i,lt,hi⟩ := p.inside
    obtain ⟨j,jt,hj⟩ := q.inside
    unfold choose
    split
    · exact ⟨i,by omega,hi⟩
    · exact ⟨a+j,by omega,by rw [plus,hj]⟩
  · intro i lt
    by_cases b : i < a
    · have v := p.minimum _ b
      unfold choose
      split <;> dsimp only <;> omega
    · have v := q.minimum (i-a) (by omega)
      rw [←plus,show a+(i-a) = i by omega] at v
      unfold choose
      split <;> dsimp only <;> omega

theorem pass (I : Index D h) (f : D → D) (k : Nat) (d : D) :
    Describes I f d (2^k) (run I f k d) := by
  induction k generalizing d with
  | zero =>
    refine ⟨rfl,⟨0,by decide,rfl⟩,?_⟩
    intro i hi
    have e : i = 0 := by omega
    subst i
    exact Nat.le_refl _
  | succ k ih =>
    rw [Nat.pow_succ,Nat.mul_two]
    exact join I ih d

def rounds (h : Nat) := Nat.log2 h + 1

def label (I : Index D h) (f : D → D) (d : D) := (run I f (rounds h) d).least

theorem member (I : Index D h) (f : D → D) (d : D) : Along f d (label I f d) := by
  obtain ⟨i,_,hi⟩ := (pass I f (rounds h) d).inside
  unfold label
  rw [←hi]
  exact follows _ _ i

theorem minimal (I : Index D h) (p : Along f x y) :
    (I.key (label I f x)).val ≤ (I.key y).val := by
  obtain ⟨i,hi,rfl⟩ := short I p
  exact (pass I f _ _).minimum _ (Nat.lt_trans hi Nat.lt_log2_self)

variable {a : D → F}
theorem agree (I : Index D h) (ok : Orbits f a) (x y : D) :
    label I f x = label I f y ↔ a x = a y := by
  have p := (ok.iff _ _).mpr (member I f x)
  have q := (ok.iff _ _).mpr (member I f y)
  constructor
  · intro e
    rw [p,q,e]
  · intro e
    have l := minimal I ((ok.iff _ _).mp (e.trans q))
    have r := minimal I ((ok.iff _ _).mp (e.symm.trans p))
    exact I.inj (Fin.ext (Nat.le_antisymm l r))

/-- Ordered by the actual dart identifiers. Valid values are the
    representatives. No extra input number for a face is needed. -/
def Representatives (I : Index D h) (f : D → D) := {d : D // label I f d = d}

def name (I : Index D h) (f : D → D) (ok : Orbits f a) (d : D) :
    Representatives I f :=
  ⟨label I f d,(agree I ok _ _).mpr ((ok.iff _ _).mpr (member I f d)).symm⟩

theorem label_orbits (I : Index D h) (ok : Orbits f a) :
    Orbits f (name I f ok) := by
  constructor
  · rintro ⟨d,hd⟩
    exact ⟨d,Subtype.ext hd⟩
  · intro x y
    constructor
    · intro e
      exact (ok.iff _ _).mp ((agree I ok x y).mp (congrArg Subtype.val e))
    · intro p
      exact Subtype.ext ((agree I ok _ _).mpr ((ok.iff _ _).mpr p))

/-- The dense enumeration is used in the Euler proof. Actual addressing
    can use the (possibly sparse) representative itself. -/
noncomputable def enum (I : Index D h) (J : Index F n) (ok : Orbits f a) :
    Index (Representatives I f) n :=
  J.change (fun s => a s.val) (fun i => name I f ok (ok.full i).choose)
    (by
      rintro ⟨d,hd⟩
      exact Subtype.ext (((agree I ok _ _).mpr (ok.full _).choose_spec).trans hd))
    (fun i => ((ok.iff _ _).mpr (member I f _)).symm.trans (ok.full i).choose_spec)

end Planar.QFace
