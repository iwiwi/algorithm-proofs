module

public import Diameter.Ring

@[expose] public section

namespace Diameter.Polygon
open Planar.QCircuit

variable {V D F : Type} {s : Set} {a b c d m : Nat}

theorem three_next (ab : a < b) (bc : b < c) :
    Consecutive (three a b c) a b ∧ Consecutive (three a b c) b c ∧
    Consecutive (three a b c) c a := by
  unfold Consecutive three
  refine ⟨⟨by omega,by omega,.inl ⟨ab,?_⟩⟩,
    ⟨by omega,by omega,.inl ⟨bc,?_⟩⟩,⟨by omega,by omega,.inr ⟨by omega,?_⟩⟩⟩ <;>
    intro i hi <;> omega

namespace Disk

variable (B : Disk V D F)

noncomputable def paint (s : Set) (a b : Nat) (x : V) := dye a b (B.color s x)

noncomputable def rim (ab : a < b) (bc : b < c) (cm : c < B.m) :
    Rim B.A B.face (B.paint (three a b c) a b) B.out :=
  let S := three_live ab bc cm
  let x := B.step S (three_next ab bc).1
  let y := B.step S (three_next ab bc).2.1
  let z := B.step S (three_next ab bc).2.2
  { ab := B.entry b
    bc := B.entry c
    ca := B.entry a
    at_ab := (B.arc _ (by omega)).1
    at_bc := (B.arc _ cm).1
    at_ca := (B.arc _ (by omega)).1
    from_ab := dye_a.mpr x.1
    to_ab := (dye_b (by omega : a ≠ b)).mpr x.2
    from_bc := (dye_b (by omega : a ≠ b)).mpr y.1
    to_bc := dye_c.mpr (by rw [y.2]; omega)
    from_ca := dye_c.mpr (by rw [z.1]; omega)
    to_ca := dye_a.mpr z.2
    only := by
      intro e he ne
      have diff : B.color (three a b c) (B.A.vertex e) ≠ B.color (three a b c) (B.A.End e) := by
        intro eq
        apply ne
        unfold paint
        rw [eq]
      have eq := (B.flip S _ he diff).1
      rcases B.selected S (B.A.End e) with ha|hb|hc
      · exact .inr (.inr (eq.trans (congrArg B.entry ha)))
      · exact .inl (eq.trans (congrArg B.entry hb))
      exact .inr (.inl (eq.trans (congrArg B.entry hc))) }

theorem connected (ab : a < b) (bc : b < c) (cm : c < B.m) (i : Tint) :
    B.A.Connected (fun x => B.paint (three a b c) a b x = i) := by
  let S := three_live ab bc cm
  let C := cells B.δ B.site S
  have conn : ∀ k, B.A.Connected (fun x => B.color (three a b c) x = k) :=
    C.connected B.dist B.draw
  cases i with
  | a => simpa only [paint,dye_a] using conn a
  | b => simpa only [paint,dye_b (by omega : a ≠ b)] using conn b
  | c =>
    have eq (v) : B.paint (three a b c) a b v = .c ↔ B.color (three a b c) v = c := by
      rw [paint,dye_c]
      have := B.selected S v
      simp only [show ∀ i, three a b c i ↔ i = a ∨ i = b ∨ i = c from fun _ => Iff.rfl] at this
      omega
    simp only [eq]
    exact conn c

theorem tri_iff (ab : a < b) (bc : b < c) (cm : c < B.m)
    (u : F) (ne : u ≠ B.out) :
    Tricolor B.A B.face (B.paint (three a b c) a b) u ↔
    Bright B.A B.face (B.color (three a b c)) u a b c := by
  unfold paint
  rw [tricolor_iff (B.inside _ ne) (by omega : a ≠ b)]
  constructor
  · rintro ⟨k,ka,kb,t⟩
    obtain ⟨d,_,eq⟩ := t.2.2
    have := B.selected (three_live ab bc cm) (B.A.vertex d)
    simp only [show ∀ i, three a b c i ↔ i = a ∨ i = b ∨ i = c from fun _ => Iff.rfl] at this
    have id : k = c := by omega
    rwa [id] at t
  exact fun h => ⟨c,by omega,by omega,h⟩

theorem unique (ab : a < b) (bc : b < c) (cm : c < B.m) :
    ∃ u, u ≠ B.out ∧ Bright B.A B.face (B.color (three a b c)) u a b c ∧
      ∀ v, v ≠ B.out → Bright B.A B.face (B.color (three a b c)) v a b c → v = u := by
  obtain ⟨u,ne,t,sole⟩ := (B.rim ab bc cm).unique_tri B.S B.inside (B.connected ab bc cm)
  exact ⟨u,ne,(B.tri_iff ab bc cm u ne).mp t,fun v h k =>
    sole v h ((B.tri_iff ab bc cm v h).mpr k)⟩

end Disk
end Diameter.Polygon
