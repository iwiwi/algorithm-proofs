module
public import Planar.QWinding

@[expose] public section

namespace Planar.QCircuit.Layout
open Planar.Target Planar.QOrder
open scoped Classical

variable {V D F : Type} {n f h m g : Nat} {A : Layout V D} {face : D → F}
  {w : D → Nat} {δ : V → V → Nat} {a b v t : V} {d e : D} {i j k l : Nat}

def Meets (δ : V → V → Nat) (a v b t : V) :=
  ∃ x, Via δ v a x ∧ Via δ t b x

theorem Distances.bridge (E : A.Distances w δ) (z : A.Uses w δ v d a) :
    Via δ v a (A.vertex d) ∧ Via δ v a (A.End d) := by
  refine ⟨((E.uses ..).mp z).2,?_⟩
  have e := E.triangle a (A.vertex d) (A.End d)
  have f := E.single d
  have t := E.triangle a (A.End d) v
  unfold Via Uses at *
  omega

namespace Model
variable (C : A.Model face n h f w δ) (L : A.Listing face m) (R : A.Listing face g)

include C
theorem route (z : A.sent w δ a v d ≠ 0) :
    Via δ v a (A.vertex d) ∧ Via δ v a (A.End d) := by
  rcases (C.E.sent_ne C.G.toValid C.c ..).mp z with p|p
  · exact C.E.bridge p
  · obtain ⟨x,y⟩ := C.E.bridge p
    rw [End,C.G.dual] at y
    exact ⟨y,x⟩

theorem start (a v : V) : Via δ v a a := by rw [Via,C.E.zero,Nat.zero_add]

theorem finish (a v : V) : Via δ v a v := by rw [Via,C.E.zero,Nat.add_zero]

theorem collision {P : D → Int} (jumps : A.Spokes P d e)
    (support : ∀ z, A.acrossEdge P z ≠ 0 →
      A.sent w δ (A.vertex d) v z ≠ 0 ∨ A.sent w δ (A.vertex e) t z ≠ 0) :
    Meets δ (A.vertex d) v (A.vertex e) t := by
  apply Classical.byContradiction
  intro no
  let f x := light (Via δ v (A.vertex d) x)
  have outside (x) (p : Via δ t (A.vertex e) x) : f x = 0 :=
    ite_eq_right (fun q => no ⟨_,q,p⟩)
  have h := jumps.pairing C.G.toValid C.G.darts f
  have z : pairSum C.G.darts (A.acrossEdge P) (A.grad f) = 0 := by
    apply add_zero
    intro u _
    by_cases b : A.acrossEdge P u = 0
    · rw [b,Int.zero_mul]
    rw [grad]
    rcases support u b with i|i
    · obtain ⟨left,right⟩ := C.route i
      have v : f (A.vertex u) = 1 := ite_eq_left left
      have w : f (A.End u) = 1 := ite_eq_left right
      rw [v,w,Int.sub_self,Int.mul_zero]
    · obtain ⟨left,right⟩ := C.route i
      rw [outside _ left,outside _ right,Int.sub_self,Int.mul_zero]
  have inside : f (A.vertex d) = 1 := ite_eq_left (C.start _ _)
  rw [z,inside,outside _ (C.start _ _)] at h
  omega

theorem sides (p : i < j) (q : j < m) (r : k < l) (s : l < g)
    (same : C.wind L R i k = C.wind L R j l) :
    C.level L i j (R.point k) (face R.first) = 0 ∧
    C.transpose.level R k l (L.point j) (face L.first) = 0 := by
  have := C.wind_src L R p q k
  have := C.wind_dst L R r s j
  have := C.level_bit L i j (R.point k) (face R.first)
  have := C.transpose.level_bit R k l (L.point j) (face L.first)
  omega

noncomputable def strip (i j k l : Nat) (d : D) :=
  max (C.side L i j (R.point k) d - C.transpose.side R k l (L.point j) d) 0

theorem strip_spokes (diff : face L.first ≠ face R.first)
    (p : i < j) (q : j < m) (r : k < l) (s : l < g)
    (same : C.wind L R i k = C.wind L R j l) :
    A.Spokes (C.strip L R i j k l) (L.atD i) (L.atD j) := by
  obtain ⟨source,target⟩ := C.sides L R p q r s same
  intro d
  by_cases on : face L.first = face d
  · have u (z) (e : face L.first = face z) :
        C.strip L R i j k l z = C.side L i j (R.point k) z := by
      have no : face R.first ≠ face z := fun t => diff (e.trans t.symm)
      rw [strip,C.transpose.level_remote R r s _ no,←e,target,Int.sub_zero]
      have a : C.side L i j (R.point k) z = 0 ∨ C.side L i j (R.point k) z = 1 :=
        L.gap_valid ..
      omega
    rw [jump,u _ (on.trans (C.G.regions.fixed _).symm),u _ on]
    exact L.sector_step C.G (C.root L (R.point k)) p q d
  · by_cases there : face R.first = face d
    · have z (x) (e : face R.first = face x) : C.strip L R i j k l x = 0 := by
        have h : face L.first ≠ face x := fun t => diff (t.trans e.symm)
        rw [strip,C.level_remote L p q _ h,←e,source]
        have a : C.transpose.side R k l (L.point j) x = 0 ∨
            C.transpose.side R k l (L.point j) x = 1 := R.gap_valid ..
        omega
      have ne (x) (u : x < m) : A.next d ≠ L.atD x :=
        fun e => on ((L.same x u).trans ((congrArg face e).symm.trans (C.G.regions.fixed _)))
      rw [jump,z _ (there.trans (C.G.regions.fixed _).symm),z _ there]
      simp [light,ne i (by omega),ne j q]
    · have left := L.sector_step C.G (C.root L (R.point k)) p q d
      have right := R.sector_step C.G (C.transpose.root R (L.point j)) r s d
      have ne (x) (u : x < g) : A.next d ≠ R.atD x :=
        fun e => there ((R.same x u).trans ((congrArg face e).symm.trans (C.G.regions.fixed _)))
      simp only [light,ne k (by omega),ne l s,ite_false,Int.sub_self] at right
      have z (x) (u : x < m) : A.next d ≠ L.atD x :=
        fun e => on ((L.same x u).trans ((congrArg face e).symm.trans (C.G.regions.fixed _)))
      simp only [light,z i (by omega),z j q,ite_false,Int.sub_self] at left ⊢
      unfold jump at left right
      rw [jump,strip,strip]
      change C.side _ _ _ _ _ - C.side _ _ _ _ _ = 0 at left
      change C.transpose.side _ _ _ _ _ - C.transpose.side _ _ _ _ _ = 0 at right
      rw [Int.sub_eq_zero.mp left,Int.sub_eq_zero.mp right,Int.sub_self]

end Model
end Planar.QCircuit.Layout
