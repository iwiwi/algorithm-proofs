module

public import Diameter.Rotation.Target

@[expose] public section

/- Adapted from the rotation-system library in
   Breaking the Two-Thirds Barrier for Online Dynamic Planar Distances
   (Apache License 2.0). Modified for Lean 4.37 and the module system.
   See NOTICE and LICENSE. -/

/-! Combinatorial maps use a corner per directed incidence. The next
    corner on a face is the rotation of the opposite incidence. -/
namespace Planar.Target.Along

variable {D : Type} {f : D → D} {x y z : D}

theorem single (f : D → D) (x : D) : Along f x (f x) := .more .refl

theorem trans (a : Along f x y) (b : Along f y z) : Along f x z := by
  induction b with
  | refl => exact a
  | more _ ih => exact .more ih

theorem lift {A : Type} {g : A → A} (u : D → A)
    (step : ∀ d, Along g (u d) (u (f d))) (p : Along f x y) : Along g (u x) (u y) := by
  induction p with
  | refl => exact .refl
  | more _ ih => exact ih.trans (step _)

theorem invariant {A : Type} {u : D → A}
    (step : ∀ d, u (f d) = u d) (p : Along f x y) : u x = u y := by
  induction p with
  | refl => rfl
  | more _ ih => exact ih.trans (step _).symm

theorem transport (P : D → Prop) (step : ∀ d, P d → P (f d))
    (p : Along f x y) (h : P x) : P y := by
  induction p with
  | refl => exact h
  | more _ ih => exact step _ ih

end Planar.Target.Along

namespace Planar.QCircuit
open Planar.Target

variable {D V F : Type}

/-- Fibres are precisely the cycles of a permutation. We also require
    each label to be represented, including any degree-one vertex. -/
structure Orbits (f : D → D) (a : D → V) : Prop where
  full : ∀ v, ∃ d, a d = v
  iff : ∀ x y, a x = a y ↔ Along f x y

namespace Orbits

variable {f : D → D} {a : D → V} (O : Orbits f a)
include O

theorem fixed (d : D) : a (f d) = a d :=
  ((O.iff _ _).mpr (.more .refl)).symm

theorem backward (d : D) : Along f (f d) d :=
  (O.iff _ _).mp (O.fixed d)

theorem onto (d : D) : ∃ e, f e = d := by
  have h : ∀ x y, Along f x y → x = y ∨ ∃ e, f e = y := by
    intro x y p
    cases p with
    | refl => exact .inl rfl
    | more => exact .inr ⟨_,rfl⟩
  rcases h _ _ (O.backward d) with eq|hit
  · exact ⟨d,eq⟩
  · exact hit

end Orbits

/-- A finite indexing including an inverse available on valid
    addresses. Iterating valid indices enumerates values exactly once. -/
structure Index (A : Type) (n : Nat) where
  key : A → Fin n
  val : Fin n → A
  left : ∀ a, val (key a) = a
  right : ∀ i, key (val i) = i

namespace Index

variable {n m : Nat} {A B : Type}

def fin (n : Nat) : Index (Fin n) n := ⟨id,id,fun _ => rfl,fun _ => rfl⟩

def list (I : Index A n) := List.ofFn I.val

theorem length (I : Index A n) : I.list.length = n := by simp [list]

theorem all (I : Index A n) (a : A) : a ∈ I.list :=
  List.mem_ofFn.mpr ⟨_,I.left a⟩

theorem inj (I : Index A n) {a b : A} (h : I.key a = I.key b) : a = b := by
  rw [←I.left a,←I.left b,h]

theorem unique (I : Index A n) : I.list.Nodup := by
  apply List.nodup_iff_pairwise_ne.mpr
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [list,List.getElem_ofFn] at eq
  have e := congrArg I.key eq
  simp only [I.right] at e
  exact Nat.ne_of_lt lt (congrArg Fin.val e)

def cast (I : Index A n) (h : n = m) : Index A m := h ▸ I

def change (I : Index A n) (f : B → A) (g : A → B)
    (fg : ∀ b, g (f b) = b) (gf : ∀ a, f (g a) = a) : Index B n where
  key b := I.key (f b)
  val i := g (I.val i)
  left b := by rw [I.left,fg]
  right i := by rw [gf,I.right]

def sum (I : Index A n) (J : Index B m) : Index (Sum A B) (n+m) where
  key
    | .inl a => ⟨(I.key a).val,by omega⟩
    | .inr b => ⟨n+(J.key b).val,by omega⟩
  val i :=
    if h : i.val < n then .inl (I.val ⟨i.val,h⟩)
    else .inr (J.val ⟨i.val-n,by omega⟩)
  left a := by
    cases a with
    | inl a => simp only [(I.key a).isLt,↓reduceDIte,Fin.eta,I.left]
    | inr b =>
      simp only [Nat.not_lt.mpr (Nat.le_add_right n _),↓reduceDIte]
      have e : (⟨n+(J.key b).val-n,by omega⟩ : Fin m) = J.key b := Fin.ext (by simp)
      rw [e,J.left]
  right i := by
    by_cases hi : i.val < n
    · simp only [hi,↓reduceDIte,I.right,Fin.eta]
    · simp only [hi,↓reduceDIte,J.right]
      exact Fin.ext (by simp only; omega)

def times (I : Index A n) (J : Index B m) : Index (A × B) (n*m) where
  key p := ⟨(I.key p.1).val*m+(J.key p.2).val,by
    have h := Nat.mul_le_mul_right m (I.key p.1).isLt
    rw [Nat.succ_mul] at h
    omega⟩
  val i := by
    have pos : 0 < m := by
      apply Classical.byContradiction
      intro h
      have eq : m = 0 := by omega
      have := i.isLt
      have zero : n*m = 0 := by rw [eq,Nat.mul_zero]
      omega
    exact (I.val ⟨i.val/m, (Nat.div_lt_iff_lt_mul pos).mpr i.isLt⟩,
           J.val ⟨i.val%m,Nat.mod_lt _ pos⟩)
  left p := by
    obtain ⟨a,b⟩ := p
    have lt := (J.key b).isLt
    have h : 0 < m := by omega
    have s : ((I.key a).val*m+(J.key b).val)/m = (I.key a).val := by
      rw [Nat.add_comm,Nat.add_mul_div_right _ _ h,Nat.div_eq_of_lt lt,Nat.zero_add]
    have t : ((I.key a).val*m+(J.key b).val)%m = (J.key b).val := by
      rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt lt]
    exact Prod.ext ((congrArg I.val (Fin.ext s)).trans (I.left a))
      ((congrArg J.val (Fin.ext t)).trans (J.left b))
  right i := by
    apply Fin.ext
    simp only [I.right,J.right]
    rw [Nat.mul_comm,Nat.add_comm,Nat.mod_add_div]

def bool : Index Bool 2 where
  key
    | false => 0
    | true => 1
  val i := decide (i.val = 1)
  left b := by cases b <;> decide
  right i := by
    have d : i = 0 ∨ i = 1 := by omega
    rcases d with rfl|rfl <;> decide

end Index

/-- A combinatorial presentation. Vertices and darts need not use
    consecutive machine addresses in the mathematical proofs. -/
structure Layout (V D : Type) where
  vertex : D → V
  rev : D → D
  rot : D → D

namespace Layout

def next (A : Layout V D) (d : D) := A.rot (A.rev d)

def Linked (A : Layout V D) :=
  ∀ p : V → Prop, (∀ d, p (A.vertex d) → p (A.vertex (A.rev d))) →
    ∀ x y, p x → p y

structure Valid (A : Layout V D) (face : D → F) : Prop where
  dual : ∀ d, A.rev (A.rev d) = d
  different : ∀ d, A.rev d ≠ d
  stars : Orbits A.rot A.vertex
  regions : Orbits A.next face
  link : A.Linked

def Simple (A : Layout V D) :=
  (∀ d, A.vertex d ≠ A.vertex (A.rev d)) ∧
  ∀ d e, A.vertex d = A.vertex e → A.vertex (A.rev d) = A.vertex (A.rev e) → d = e

/-- Counts the darts instead of choosing an orientation of every edge. -/
structure Sphere (A : Layout V D) (face : D → F) (n h f : Nat) extends Valid A face where
  vertices : Index V n
  darts : Index D h
  faces : Index F f
  euler : 2*(n+f) = h+4

end Layout

variable {n m k : Nat}

def original (g : Map n m k) : Layout (Fin n) (Dart (m+k)) :=
  ⟨g.atV,flip,g.rot⟩

theorem input_sphere (g : Map n m k) (ok : spherical g) :
    ∃ f, ∃ face : Dart (m+k) → Fin f,
      Nonempty ((original g).Sphere face n ((m+k)*2) f) := by
  obtain ⟨_,s,v,l,f,e,face,a,b⟩ := ok
  refine ⟨f,face,⟨⟨⟨?_,?_,⟨v,s⟩,⟨a,b⟩,l⟩,Index.fin n,
    (Index.fin _).times Index.bool,Index.fin _,by omega⟩⟩⟩
  · rintro ⟨i,b⟩
    cases b <;> rfl
  · rintro ⟨i,b⟩
    cases b <;> simp [original,Target.flip]

end Planar.QCircuit
