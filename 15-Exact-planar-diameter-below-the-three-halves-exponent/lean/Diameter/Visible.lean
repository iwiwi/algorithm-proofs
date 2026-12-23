module

public import Diameter.Shades

@[expose] public section

/-!
# Detecting arbitrary third colors

For a fixed ordered pair of labels, all other labels are combined
into the third tint. No connectivity of this union is needed.
-/

namespace Diameter.Polygon

open Planar.QCircuit

variable {V D F : Type} {A : Layout V D} {face : D → F} {u : F}
  {p : V → Nat} {a b c : Nat} {h : Nat}

def Seen (A : Layout V D) (face : D → F) (p : V → Nat) (u : F) (a : Nat) :=
  ∃ d, face d = u ∧ p (A.vertex d) = a

def Bright (A : Layout V D) (face : D → F) (p : V → Nat) (u : F) (a b c : Nat) :=
  Seen A face p u a ∧ Seen A face p u b ∧ Seen A face p u c

theorem seen_iff (t : Triangle A face u) :
    Seen A face p u a ↔ p (A.vertex t.x) = a ∨ p (A.vertex t.y) = a ∨ p (A.vertex t.z) = a := by
  constructor
  · rintro ⟨d,hd,k⟩
    rcases t.cover d hd with rfl|rfl|rfl
    · exact .inl k
    · exact .inr (.inl k)
    exact .inr (.inr k)
  rintro (e|e|e)
  · exact ⟨_,t.fx,e⟩
  · exact ⟨_,t.fy,e⟩
  exact ⟨_,t.fz,e⟩

theorem triangle_distinct (t : Triangle A face u) {col : V → Tint} :
    Tricolor A face col u ↔ col (A.vertex t.x) ≠ col (A.vertex t.y) ∧
      col (A.vertex t.x) ≠ col (A.vertex t.z) ∧ col (A.vertex t.y) ≠ col (A.vertex t.z) := by
  constructor
  · intro hit
    have x := hit t.x t.fx
    have y := hit t.y t.fy
    have z := hit t.z t.fz
    unfold changes at *
    rw [t.dxy] at x
    rw [t.dyz] at y
    rw [t.dzx] at z
    exact ⟨x,Ne.symm z,y⟩
  rintro ⟨x,z,y⟩ d hd
  rcases t.cover d hd with rfl|rfl|rfl
  · unfold changes; rw [t.dxy]; exact x
  · unfold changes; rw [t.dyz]; exact y
  unfold changes; rw [t.dzx]; exact Ne.symm z

theorem tint_all (x y z : Tint) :
    (x ≠ y ∧ x ≠ z ∧ y ≠ z) ↔
    (x = .a ∨ y = .a ∨ z = .a) ∧ (x = .b ∨ y = .b ∨ z = .b) ∧
      (x = .c ∨ y = .c ∨ z = .c) := by
  cases x <;> cases y <;> cases z <;> decide

theorem tricolor_iff (t : Triangle A face u) (ne : a ≠ b) :
    Tricolor A face (fun x => dye a b (p x)) u ↔
    ∃ c, c ≠ a ∧ c ≠ b ∧ Bright A face p u a b c := by
  rw [triangle_distinct t,tint_all]
  simp only [dye_a,dye_b ne,dye_c,Bright,seen_iff t]
  constructor
  · rintro ⟨x,y,h|h|h⟩
    · exact ⟨_,h.1,h.2,x,y,.inl rfl⟩
    · exact ⟨_,h.1,h.2,x,y,.inr (.inl rfl)⟩
    exact ⟨_,h.1,h.2,x,y,.inr (.inr rfl)⟩
  rintro ⟨c,h,k,x,y,z⟩
  exact ⟨x,y,by omega⟩

theorem tricolor_one (t : Triangle A face u) {col : V → Tint}
    (tri : Tricolor A face col u) {d e : D} (hd : face d = u) (he : face e = u)
    (eq : col (A.vertex d) = col (A.vertex e)) : d = e := by
  obtain ⟨x,y,z⟩ := (triangle_distinct t).mp tri
  rcases t.cover d hd with rfl|rfl|rfl <;>
    rcases t.cover e he with rfl|rfl|rfl <;> first | rfl | contradiction | exact (x eq.symm).elim | exact (y eq.symm).elim | exact (z eq.symm).elim

theorem visible_neighbors (ok : A.Valid face) (t : Triangle A face u)
    (sa : Seen A face p u a) (sb : Seen A face p u b) (ne : a ≠ b) :
    ∃ d, p (A.vertex d) = a ∧ p (A.End d) = b := by
  have go {d : D} (h : p (A.vertex d) = b) (k : p (A.End d) = a) :
      ∃ e, p (A.vertex e) = a ∧ p (A.End e) = b :=
    ⟨A.rev d,k,by rw [Layout.End,ok.dual]; exact h⟩
  rcases (seen_iff t).mp sa with x|x|x <;>
    rcases (seen_iff t).mp sb with y|y|y
  · omega
  · exact ⟨t.x,x,by rw [t.dxy,y]⟩
  · exact go y (by rw [t.dzx,x])
  · exact go y (by rw [t.dxy,x])
  · omega
  · exact ⟨t.y,x,by rw [t.dyz,y]⟩
  · exact ⟨t.z,x,by rw [t.dzx,y]⟩
  · exact go y (by rw [t.dyz,x])
  omega

end Diameter.Polygon
