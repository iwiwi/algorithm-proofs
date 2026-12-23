module

public import Diameter.TrimMap

@[expose] public section

namespace Diameter.Separator

open Planar.QCircuit Planar.QCircuit.Layout

variable {V D F : Type} {n h f k t i j l : Nat} {A : Layout V D} {face : D → F}
  {a : A.Tree} {s : Stripe a face} {P : F → Prop} {p core : F → Bool}
  {x y : F} {e : D} {level : V → Nat} {w : F → Nat}

theorem large_component (S : A.Sphere face n h f) (tri : A.Tri)
    (bfs : a.Shallow (fun _ => True)) (pos : 0 < S.faces.weight w)
    (around : Around a S.darts t l i j) (off : ¬Giant a face S.faces w j)
    (big : S.faces.weight w < 12*S.faces.mass w (Ice a face j y)) :
    Short S w (10*t+2) (Ice a face j y) := by
  let B := Ice a face j y
  have size : 12*S.faces.mass w B ≤ 11*S.faces.weight w :=
    Nat.le_of_not_lt (fun h => off ⟨y,h⟩)
  have sum := S.faces.split_mass w B
  change S.faces.weight w < 12*S.faces.mass w B at big
  obtain ⟨u,hu⟩ := S.faces.nonempty w (P:=B) (by omega)
  obtain ⟨v,hv⟩ := S.faces.nonempty w (P:=Layout.Neg B) (by omega)
  have yes : (A.mirror face).Connected B := Component.connected S.toValid.mirror _ _
  have rim := upper_rim S.toValid tri bfs (Nat.zero_lt_of_lt around.after) y
  have small : S.darts.count (A.Cross face B) ≤ S.darts.count (Horizontal a j) :=
    S.darts.mono _ rim.level
  have := around.upper
  change Short S w (10*t+2) B
  exact ⟨⟨yes,rim.outer,Layout.change S.toValid.mirror hu hv⟩,⟨by omega,by omega⟩,by omega⟩

def band (g : Data V D F n h f) (level : V → Nat) (e : D) (j : Nat)
    (lower upper : Components.Classes F) (x : F) (v : F) :=
  lower.group x v &&
    !(decide (j < max (level (g.A.vertex e)) (level (g.A.End e))) && upper.group (g.face e) v)

theorem narrow (S : A.Sphere face n h f) (cap : Separator.Fits n h f k)
    (tri : A.Tri) (lev : ∀ x, level x = a.depth x)
    (cy : Cycle a face P e) (bal : Balanced S.faces w 4 P)
    (pos : 0 < S.faces.weight w) (f0 : ∀ v, p v = true ↔ P v)
    (around : Around a S.darts t l i j) {L R : Components.Classes F}
    (low : Components.Weighed (A.mirror face) S.faces w (Cold a face i) L)
    (high : Components.Weighed (A.mirror face) S.faces w (Cold a face j) R)
    (hl : 11*S.faces.weight w < 12*S.faces.mass w (Ice a face i x))
    (hr : ∀ y, Light S.faces w (Ice a face j y)) :
    let c := band (data S) level e j L R x
    let z := trim (data S) p c (face e) k
    Short S w (10*t+2) (color z.out) ∧ z.work ≤ trimCost f h k := by
  have lt := Nat.lt_of_le_of_lt around.before around.after
  obtain ⟨s,lo,hi,bot,top,active,good⟩ := cy.select tri lt x
  have eq (v : F) : band (data S) level e j L R x v = true ↔ s.core v := by
    have h : s.top v ↔ j < peak a e ∧ Ice a face j (face e) v := by
      constructor
      · intro t
        have more := Nat.lt_of_not_ge (fun l => good.quiet (by rwa [hi]) v t)
        exact ⟨more,by rcases top with no|yes; exact (no _ t).elim; rwa [←yes]⟩
      rintro ⟨big,q⟩
      obtain ⟨y,yin⟩ := active big
      rcases top with no|yes
      · exact (no _ yin).elim
      rwa [yes]
    simp [band,data,Bool.eq_false_iff,ne_eq,lev,low.group,high.group,Stripe.core,bot,h,
      Layout.Neg,peak,Ice]
    by_cases z : j < max (a.depth (A.vertex e)) (a.depth (A.End e))
    · simp [z,Nat.not_le_of_lt z]
    simp [z,Nat.le_of_not_gt z]
  have light : Light S.faces w s.bottom := by
    unfold Light
    rw [bot]
    have := S.faces.split_mass w (Ice a face i x)
    omega
  have upper : Light S.faces w s.top := by
    rcases top with no|yes
    · unfold Light; rw [S.faces.zero w no]; omega
    rw [yes]; exact hr _
  have full := saved s S.faces w light upper bal.1
  have rev := saved s S.faces w light upper bal.2
  obtain ⟨bond,sub,matchOn,cost⟩ := trim_spec S cap cy good (face e) f0 eq
    (S.faces.nonempty w (by omega)) (S.faces.nonempty w (by omega))
  have b := cy.length good sub S.darts
  rw [lo,hi] at b
  have := around.flat
  have := around.upper
  have := around.close
  exact ⟨⟨bond,⟨Nat.le_trans full (Nat.mul_le_mul_left _ (S.faces.mono w
    (fun v h => Eq.mpr (matchOn v h.1) h.2))),Nat.le_trans rev (Nat.mul_le_mul_left _
    (S.faces.mono w (fun v h u => h.2 (Eq.mp (matchOn v h.1) u))))⟩,by omega⟩,cost⟩

end Diameter.Separator
