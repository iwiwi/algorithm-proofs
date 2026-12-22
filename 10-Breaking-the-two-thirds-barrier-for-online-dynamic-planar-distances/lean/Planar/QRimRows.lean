module
public import Planar.QMakeTiles
public import Planar.QLens

@[expose] public section

namespace Planar.QFast
open Planar.QCircuit Planar.QPiece Planar.QBox Planar.Credit

variable {m n : Nat}

theorem log_mono (h : m ≤ n) : m.log2 ≤ n.log2 := by
  by_cases z : m = 0
  · simp [z]
  · exact Nat.le_of_lt_succ ((Nat.log2_lt z).mpr (Nat.lt_of_le_of_lt h Nat.lt_log2_self))

theorem square_total {J : Type} (L : List J) (f : J → Nat) :
    total (fun i => total (fun j => f i+f j) L) L = 2*L.length*total f L := by
  simp only [total_add,total_const]
  have t := total_scale L L.length f
  simp only [Nat.mul_comm _ L.length] at t ⊢
  rw [t]
  grind


end Planar.QFast

namespace Planar.QPiece.Piece
open Planar.QCircuit Planar.QCircuit.Layout Planar.QFast Planar.QBox Planar.Credit
open scoped Classical

variable (p : Piece) (S : p.V → Prop) (x : p.V) (j k : p.F)

noncomputable def corner : p.D :=
  if h : p.active x then h.choose else (p.G.stars.full x).choose

theorem positioned (m : p.active x) :
    p.A.vertex (p.corner x) = x ∧ p.region.hole (p.face (p.corner x)) := by
  rw [corner,dite_eq_left m];exact m.choose_spec

noncomputable def rimList := p.G.faces.select p.region.hole

noncomputable def onFace (j : p.F) (x : p.V) := S x ∧ p.face (p.corner x) = j

noncomputable def ordered (j : p.F) :=
  (p.G.vertices.select (p.onFace S j)).map
    (fun x => offset p.A.next (p.beginAt j) (p.corner x))

theorem inside_ordered (j : p.F) : inside (p.ordered S j) (p.rim j) := by
  intro i u
  obtain ⟨x,m,rfl⟩ := List.mem_map.mp u
  exact p.offset_in _ ((p.G.vertices.mem _ _).mp m).2

theorem point_corner (e : p.face (p.corner x) = j) (m : p.active x) :
    (p.line j).point (offset p.A.next (p.beginAt j) (p.corner x)) = x := by
  have v := offset_ok ((p.G.regions.iff _ _).mp ((p.begins j).trans e.symm))
  exact (congrArg p.A.vertex v.1).trans (p.positioned x m).1

variable {p S}
theorem points_iff (marked : ∀ x, S x → p.active x) :
    points (p.line j).point (p.ordered S j) x ↔ p.onFace S j x := by
  constructor
  · rintro ⟨i,m,rfl⟩
    obtain ⟨v,u,rfl⟩ := List.mem_map.mp m
    have q := (p.G.vertices.mem _ _).mp u
    rw [p.point_corner v j q.2 (marked v q.1)]
    exact q
  · intro u
    exact ⟨_,List.mem_map.mpr ⟨_,(p.G.vertices.mem _ x).mpr u,rfl⟩,
      p.point_corner _ _ u.2 (marked _ u.1)⟩

theorem selected (marked : ∀ x, S x → p.active x) :
    total (fun j => (p.ordered S j).length) p.rimList = p.G.vertices.count S := by
  have z := p.G.vertices.bins_mass p.rimList (p.G.faces.distinct _)
    S (fun x => p.face (p.corner x)) (fun x u =>
      (p.G.faces.mem _ _).mpr (p.positioned x (marked x u)).2)
  refine Eq.trans (total_congr _ _ _ ?_) z
  intro j _
  simp only [ordered,List.length_map,p.G.vertices.len]
  rfl

theorem has_face (marked : ∀ x, S x → p.active x) :
    (∃ j ∈ p.rimList, p.onFace S j x) ↔ S x :=
  ⟨fun ⟨_,_,u⟩ => u.1,fun h => ⟨_,(p.G.faces.mem _ _).mpr
    (p.positioned x (marked _ h)).2,h,rfl⟩⟩

variable (p S) {pad cap : Nat} (c : p.A.Code pad cap) (w : p.D → Nat)
noncomputable def across (j k : p.F) :=
  if j = k then selfTiles (p.line j) (snap c w).dist (p.ordered S j) else
    twoTiles (snap c w).model (p.line j) (p.line k) (p.ordered S j) (p.ordered S k)

noncomputable def markedTiles :=
  p.rimList.flatMap fun j => p.rimList.flatMap (p.across S c w j)

variable {p S}

theorem across_ok (marked : ∀ x, S x → p.active x) :
    Represents (p.across S c w j k)
      (Product (p.onFace S j) (p.onFace S k) (snap c w).dist) := by
  have e (i : p.F) :
      points (p.line i).point (p.ordered S i) = p.onFace S i :=
    funext fun v => propext (points_iff v i marked)
  rw [←e j,←e k,across]
  split
  · rename_i q;subst k
    exact (same_face (snap c w).model _ (p.inside_ordered S j)).1
  · rename_i q
    have ne : p.face (p.line j).first ≠ p.face (p.line k).first := by
      change p.face (p.beginAt j) ≠ p.face (p.beginAt k)
      rwa [p.begins,p.begins]
    exact (different_faces (snap c w).model _ _ ne
      (p.inside_ordered S j) (p.inside_ordered S k)).1

theorem marked_rep (marked : ∀ x, S x → p.active x) :
    Represents (p.markedTiles S c w) (Product S S (snap c w).dist) := by
  apply (together (L:=p.rimList) (fun j _ =>
    together (L:=p.rimList) (fun k _ => across_ok j k c w marked))).change
  intro x y a
  constructor
  · rintro ⟨j,_,k,_,u,v,h⟩
    exact ⟨u.1,v.1,h⟩
  · rintro ⟨u,v,h⟩
    obtain ⟨j,m,t⟩ := (has_face x marked).mpr u
    obtain ⟨k,n,z⟩ := (has_face y marked).mpr v
    exact ⟨j,m,k,n,t,z,h⟩


theorem across_bound (S : p.V → Prop) :
    grid (p.across S c w j k) ≤
      6*(p.h.log2+2)*((p.ordered S j).length+(p.ordered S k).length) := by
  rw [across]
  split
  · rename_i q;subst k
    have u := (same_face (snap c w).model (p.line j) (p.inside_ordered S j)).2
    have e := log_mono (show p.rim j ≤ p.h from p.G.darts.bound _)
    rw [←Nat.two_mul]
    exact Nat.le_trans u (Nat.mul_le_mul_right _ (by omega))
  · rename_i q
    have ne : p.face (p.line j).first ≠ p.face (p.line k).first := by
      change p.face (p.beginAt j) ≠ p.face (p.beginAt k)
      rwa [p.begins,p.begins]
    have u := (different_faces (snap c w).model _ _ ne
      (p.inside_ordered S j) (p.inside_ordered S k)).2
    have e := log_mono (show p.rim k ≤ p.h from p.G.darts.bound _)
    exact Nat.le_trans u (Nat.mul_le_mul_right _ (by omega))

theorem marked_grid (marked : ∀ x, S x → p.active x) :
    grid (p.markedTiles S c w) ≤
      12*(p.h.log2+2)*p.holes*p.G.vertices.count S := by
  let W := fun j => (p.ordered S j).length
  have u := total_le p.rimList (fun j => total (fun k => grid (p.across S c w j k)) p.rimList)
    (fun j => total (fun k => 6*(p.h.log2+2)*(W j+W k)) p.rimList)
    (fun j _ => total_le _ _ _ (fun k _ => across_bound j k c w S))
  simp only [total_scale,square_total] at u
  have e : p.rimList.length = p.holes := p.G.faces.len _
  rw [e,show total W p.rimList = _ from selected marked] at u
  unfold markedTiles
  simp only [grid_total]
  exact Nat.le_trans u (by apply Nat.le_of_eq;grind)

end Planar.QPiece.Piece
