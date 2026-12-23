module

public import Diameter.Rotation.QMass
public import Diameter.Rotation.QFace

@[expose] public section

/- Adapted from the rotation-system library in
   Breaking the Two-Thirds Barrier for Online Dynamic Planar Distances
   (Apache License 2.0). Modified for Lean 4.37 and the module system.
   See NOTICE and LICENSE. -/

namespace Planar.QCircuit
open Planar.Target

variable {V D F : Type} {n m h : Nat}
  {P : V → Prop} {f : D → D}

theorem get_inj {xs : List V} (u : xs.Nodup) {i j : Fin xs.length}
    (eq : xs.get i = xs.get j) : i = j := by
  have rel := List.pairwise_iff_getElem.mp (List.nodup_iff_pairwise_ne.mp u)
  apply Fin.ext
  by_cases lt : i.val < j.val
  · exact False.elim (rel _ _ i.isLt j.isLt lt eq)
  by_cases gt : j.val < i.val
  · exact False.elim (rel _ _ j.isLt i.isLt gt eq.symm)
  omega

noncomputable def Index.subtype (I : Index V n) (P : V → Prop) :
    Index {x // P x} (I.count P) := by
  let xs := I.select P
  have member (x : {x // P x}) : ∃ i, xs.get i = x.val :=
    List.mem_iff_get.mp ((I.mem _ _).mpr x.property)
  have inside (i : Fin xs.length) : P (xs.get i) :=
    (I.mem P _).mp (List.get_mem _ _)
  let J : Index {x // P x} xs.length :=
    ⟨fun x => (member x).choose,fun i => ⟨xs.get i,inside i⟩,
    fun x => Subtype.ext (member x).choose_spec,fun i =>
      get_inj (I.distinct P) (member ⟨xs.get i,inside i⟩).choose_spec⟩
  exact J.cast (I.len P)

theorem Index.subtype_same (I : Index V n) (P : V → Prop) :
    ((I.subtype P).list.map Subtype.val).Perm (I.select P) := by
  apply perm_of_unique (map_nodup (I.subtype P).unique (fun _ _ e => Subtype.ext e))
    (I.distinct P)
  intro x
  rw [I.mem]
  constructor
  · intro hit
    obtain ⟨⟨y,p⟩,_,rfl⟩ := List.mem_map.mp hit
    exact p
  · exact fun p => List.mem_map.mpr ⟨⟨x,p⟩,(I.subtype P).all _,rfl⟩

theorem Index.equal (I : Index V n) (J : Index V m) : n = m := by
  have p := perm_of_unique I.unique J.unique (fun _ => ⟨fun _ => J.all _,fun _ => I.all _⟩)
  simpa only [I.length,J.length] using p.length_eq

theorem Index.onto_inj (I : Index V n) {p : V → V} (onto : ∀ x, ∃ y, p y = x) :
    ∀ x y, p x = p y → x = y := by
  let g x := (onto x).choose
  have e : ∀ x, p (g x) = x := fun x => (onto x).choose_spec
  exact (Inverse.of_right I e).one

theorem Index.cyclic (I : Index D h) (one : ∀ x y, f x = f y → x = y)
    (x : D) : Along f (f x) x := by
  let P := Along f (f x)
  let g (p : {d // P d}) : {d // P d} := ⟨f p.val,.more p.property⟩
  have inj : ∀ u v, g u = g v → u = v :=
    fun u v e => Subtype.ext (one _ _ (congrArg Subtype.val e))
  obtain ⟨d,e⟩ := onto_of_one (I.subtype P) g inj ⟨f x,.refl⟩
  have eq : d.val = x := one _ _ (congrArg Subtype.val e)
  exact Eq.mp (congrArg P eq) d.property

theorem Index.reverse (I : Index D h) (one : ∀ x y, f x = f y → x = y)
    {x y} (p : Along f x y) : Along f y x := by
  induction p with
  | refl => exact .refl
  | more _ ih => exact (I.cyclic one _).trans ih

def Moves (f : D → D) := {U : D → Prop // ∃ d, Along f d = U}

def starts (f : D → D) (d : D) : Moves f := ⟨Along f d,d,rfl⟩

theorem Index.moves (I : Index D h) (one : ∀ x y, f x = f y → x = y) :
    Orbits f (starts f) := by
  constructor
  · rintro ⟨U,d,rfl⟩
    exact ⟨d,rfl⟩
  · intro x y
    constructor
    · intro eq
      have e : Along f x = Along f y := congrArg Subtype.val eq
      rw [e]
      exact .refl
    · intro p
      apply Subtype.ext
      funext z
      exact propext ⟨fun h => (I.reverse one p).trans h,fun h => p.trans h⟩

noncomputable def Index.faceKeys (I : Index D h) {a : D → F} (ok : Orbits f a) :
    Index F (I.count (fun d => QFace.label I f d = d)) := by
  let rep : F → D := fun v => (ok.full v).choose
  have back (v) : a (rep v) = v := (ok.full v).choose_spec
  have good (d) : a (QFace.label I f d) = a d :=
    ((ok.iff _ _).mpr (QFace.member _ _ d)).symm
  let R := I.subtype (fun d => QFace.label I f d = d)
  exact R.change (fun v => QFace.name I f ok (rep v)) (fun d => a d.val)
    (fun v => (good _).trans (back v))
    (fun d => Subtype.ext (((QFace.agree I ok _ _).mpr (back _)).trans d.property))

end Planar.QCircuit
