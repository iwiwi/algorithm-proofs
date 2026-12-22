module
public import Reach.Chart

@[expose] public section

/-! One exposed contour, or no exposed contour. The children may have
stored completely different signs. The ordinary projections suffice. -/
namespace Reach.Words
open Flux Signs Contours Gap

variable {V E : Type} {G H : Net V} {T : PredV V}
  {p : Ends V E} {L : List E} {W : List (List E)} {c : Frame V}
  {D : PredV (Sheet V)} {a b : Sheet V}

def separate (R : Rel V) : Net V := fun x y => R x.1 y.1 ∧ x.2 = y.2

theorem two_disks (R : Rel V) : Sym (separate R) :=
  fun _ _ e => ⟨e.1,congrArg Bool.not e.2⟩

theorem plain_disks (R : Rel V) : plain (separate R) = R := by
  funext x y
  apply propext
  exact ⟨fun ⟨_,_,e,_⟩ => e,fun e => ⟨false,false,e,rfl⟩⟩

theorem flat_guard {R : Rel V}
    (r : Path (fun x y => separate R x y ∧ D x ∧ D y) a b) :
    a.2 = b.2 ∧ Path (fun u v => R u v ∧ D (u,a.2) ∧ D (v,a.2)) a.1 b.1 := by
  induction r with
  | nil => exact ⟨rfl,.nil⟩
  | @step x y _ e ih =>
    have k := ih.1.trans e.1.2
    exact ⟨k,ih.2.step ⟨e.1.1,by rw [ih.1]; exact e.2.1,by rw [k]; exact e.2.2⟩⟩

theorem flat_fan {R : Rel V} {x y : V}
    (t : Star (separate R) D (x,false) (y,false)) :
    Star R (fun z => D (z,false)) x y := by
  obtain ⟨p,h,k,z⟩ := t
  obtain ⟨e,i⟩ := flat_guard h
  have j := (flat_guard k).2
  change p.2 = false at e
  rw [e] at i j
  exact ⟨p.1,i,j,by rw [← e]; exact z⟩

theorem disk_face {R : Rel V} {q : Nat → V} {n : Nat} (t : Facial R q n) :
    Facial (separate R) (fun i => (q i,false)) n := by
  intro a b c d u v w X Y s k
  obtain ⟨z,i,j⟩ := t _ _ _ _ u v w _ _ (flat_fan s) (flat_fan k)
  exact ⟨(z,false),i,j⟩

theorem components {R : Rel V} :
    Path (separate R) a b ↔ Path R a.1 b.1 ∧ a.2 = b.2 := by
  constructor
  · intro h
    induction h with
    | nil => exact ⟨.nil,rfl⟩
    | step _ e ih => exact ⟨ih.1.step e.1,ih.2.trans e.2⟩
  · cases a; cases b
    rintro ⟨r,h⟩
    simp only at r h
    cases h
    induction r with
    | nil => exact .nil
    | step _ e ih => exact ih.step ⟨e,rfl⟩

theorem remove_signs (h : Cert G H T) :
    Cert (separate (plain G)) (separate (plain H)) T := by
  refine ⟨two_disks _,two_disks _,by rw [plain_disks,plain_disks]; exact h.proj,?_⟩
  intro x y a b _
  rw [components,components,h.proj _ _ a b]

structure Disk (c : Frame V) (T : PredV V) (p : Ends V E)
    (L : List E) (W : List (List E)) : Prop where
  fit : Fitted c T
  sphere : Map p L W
  distinct : L.Nodup
  single : ∀ j, 0 < c.len j → c.len (!j) = 0
  order : ∀ j, 0 < c.len j → ∃ w, w ∈ W ∧ Rim p w (c.port j) (c.len j)

theorem disk_geometry [DecidableEq E] (g : Disk c T p L W) (h : InGraph (plain G) p L) :
    Drawn c T (separate (plain G)) := by
  have info (j) : Facial (plain G) (c.port j) (c.len j) := by
    by_cases nonempty : 0 < c.len j
    · obtain ⟨w,m,r⟩ := g.order j nonempty
      exact face g.sphere g.distinct h m r
    · intro a b i d _ k
      exact False.elim (by omega)
  refine ⟨g.fit,by rw [plain_disks]; exact info,fun j => disk_face (info j),?_,?_⟩ <;>
    intro j a b <;> rw [g.single j a] at b <;> contradiction

end Reach.Words

namespace Reach.Words
open Flux Signs Contours

theorem one_face {I E : Type} [DecidableEq E] {P Q : I → Net Nat} {A B : I → PredV Nat}
    {c : Frame Nat} {T U : PredV Nat} {base : Nat} {p : Ends Nat E}
    {L : List E} {W : List (List E)}
    (physical : Cover P (fun i => liftSet (A i)) (liftSet U))
    (privateNodes : Cover Q (fun i => liftSet (B i)) (liftSet U))
    (pieces : ∀ i, Cert (P i) (Q i) U) (keep : ∀ x, T x → U x)
    (pl : Disk c T p L W) (arcs : InGraph (plain (join P)) p L)
    (free : ∀ x, T x → x < base) :
    ∃ out : List Arc, out.length ≤ budget (total c) ∧ limited T base (total c) out ∧
      Cert (separate (plain (join P))) (graph out) T :=
  compact (disk_geometry pl arcs) (remove_signs
    ((glue physical privateNodes pieces).restrict keep)) free

end Reach.Words
