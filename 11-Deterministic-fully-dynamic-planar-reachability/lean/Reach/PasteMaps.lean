module
public import Reach.SeparateMaps

@[expose] public section

/-! Disjoint sum and rotation joins at equal labels. These operations
also allow marked corners. -/
namespace Reach.Wagner
open Flux Tape
variable {X Y V : Type}

theorem id_count (X : Type) [Listed X] : cycles (id : X → X) = pop X := by
  apply size_ran
  intro x y h
  have t := (orb_eq (f:=id) (fun {_ _} e => e)).mp h
  exact orbit_const (k:=id) (fun _ => rfl) t

theorem sum_size [Listed X] [Listed Y] {P : PredV X} {Q : PredV Y} :
    size (Sum.elim P Q) = size P + size Q := by
  obtain ⟨l,p⟩ := listing P
  obtain ⟨k,q⟩ := listing Q
  rw [p.size_eq,q.size_eq,←Ports.sums_size]
  refine Lists.size_eq ⟨Ports.sums_nd p.1 q.1,?_⟩
  rintro (x|y) <;> simp [Ports.sums,p.2,q.2]

namespace Rig
variable (s : Rig X) (d : Rig Y)

def union : Rig (X ⊕ Y) where
  r := Sum.map s.r d.r
  t := Sum.map s.t d.t
  perm := sum_inj s.perm d.perm
  inv := by rintro (u|v) <;> simp [s.inv,d.inv]

theorem face_union : (s.union d).face = Sum.map s.face d.face := by
  funext z; cases z <;> rfl

theorem mass_union [Listed X] [Listed Y] : (s.union d).mass = s.mass + d.mass := by
  have eq : (fun x => (s.union d).t x ≠ x) =
      Sum.elim (fun x => s.t x ≠ x) (fun y => d.t y ≠ y) := by
    funext z; cases z <;> simp [union]
  rw [mass,eq,sum_size,mass,mass]

theorem score_union [Listed X] [Listed Y] : (s.union d).score = s.score + d.score := by
  have r : cycles (s.union d).r = cycles s.r + cycles d.r := cycles_sum s.perm d.perm
  rw [score,r,face_union,cycles_sum (f:=s.face) (g:=d.face) s.face_inj d.face_inj,score,score]
  omega

theorem sep_l (x : X) (y : Y) : ¬ Orbit (s.union d).r (.inl x) (.inr y) := by
  rw [union]; simp [orbit_inl]

theorem sep_face (x : X) (y : Y) : ¬ Orbit (s.union d).face (.inl x) (.inr y) := by
  rw [face_union]; simp [orbit_inl]

noncomputable def paste (x : X) (y : Y) := (s.union d).rotate (.inl x) (.inr y)

theorem flat_paste [Listed X] [Listed Y] (a : s.flat) (b : d.flat) (x : X) (y : Y) :
    (s.paste d x y).flat := by
  let c := s.union d
  let j := s.paste d x y
  have l : cycles j.r + 1 = cycles c.r := join_count c.perm (s.sep_l d x y)
  have r : cycles j.face + 1 = cycles c.face := join_count c.face_inj (s.sep_face d x y)
  have t : j.score+4 = c.score := by unfold score; omega
  have e : j.mass = s.mass+d.mass := s.mass_union d
  have u : c.score = s.score+d.score := s.score_union d
  change j.mass + 4 ≤ j.score
  unfold flat at a b
  omega

theorem flat_rotate [Listed X] (h : s.flat) {x y : X}
    (n : ¬ Orbit s.r x y) (p : Orbit s.face x y) : (s.rotate x y).flat := by
  have q : x ≠ y := fun e => n (e ▸ (show Orbit s.r x x from .nil))
  have u : cycles (s.rotate x y).r + 1 = cycles s.r := join_count s.perm n
  have v : cycles (s.rotate x y).face = cycles s.face + 1 := split_count s.face_inj p q
  have e : (s.rotate x y).mass = s.mass := rfl
  unfold flat score at h ⊢; omega

theorem paste_face [Listed X] [Listed Y] (x : X) (y : Y)
    {u : X} {v : Y} (a : Orbit s.face x u) (b : Orbit d.face y v) :
    Orbit (s.paste d x y).face (.inl u) (.inr v) := by
  apply (turn_cases (s.union d).face_inj (s.sep_face d x y)).mpr
  right; left
  rw [s.face_union d,orbit_inl,orbit_inr]
  exact ⟨⟨x,rfl,orb_rev s.face_inj a⟩,⟨y,rfl,orb_rev d.face_inj b⟩⟩

end Rig

variable {s : Rig X} {d : Rig Y} {p : X → V} {q : Y → V} {a b u v : V}

theorem ink_union :
    ink (s.union d) (Sum.elim p q) u v ↔ ink s p u v ∨ ink d q u v := by
  constructor
  · rintro ⟨x,t,f,g⟩
    cases x with
    | inl x => exact .inl ⟨x,fun e => t (congrArg Sum.inl e),f,g⟩
    | inr y => exact .inr ⟨y,fun e => t (congrArg Sum.inr e),f,g⟩
  rintro (⟨x,t,f,g⟩|⟨y,t,f,g⟩)
  · exact ⟨.inl x,fun e => t (Sum.inl.inj e),f,g⟩
  exact ⟨.inr y,fun e => t (Sum.inr.inj e),f,g⟩

theorem star_union (l : locates s p) (r : locates d q) {x y : X ⊕ Y} :
    Orbit (s.union d).r x y ↔ Sum.elim p q x = Sum.elim p q y ∧ x.isLeft = y.isLeft := by
  cases x <;> cases y <;> simp [Rig.union,orbit_inl,orbit_inr,l _ _,r _ _]

theorem star_paste [Listed X] [Listed Y] (l : locates s p) (r : locates d q)
    {i : X} {j : Y} (u : p i = a) (v : q j = a) (x y : X ⊕ Y) :
    Orbit (s.paste d i j).r x y ↔
      Sum.elim p q x = Sum.elim p q y ∧ (x.isLeft = y.isLeft ∨ Sum.elim p q x = a) := by
  change Orbit (turn (s.union d).r (.inl i) (.inr j)) x y ↔ _
  rw [turn_cases (s.union d).perm (s.sep_l d i j)]
  simp only [star_union l r,Sum.elim_inl,Sum.elim_inr,u,v]
  cases x <;> cases y <;> simp <;> grind

theorem star_twice [Listed X] [Listed Y] (l : locates s p) (r : locates d q)
    {i t : X} {j w : Y} (u : p i = a) (v : q j = a) (g : p t = b) (h : q w = b)
    (ne : a ≠ b) (all : ∀ x y, p x = q y → p x = a ∨ p x = b) :
    ¬Orbit (s.paste d i j).r (.inl t) (.inr w) ∧
    locates ((s.paste d i j).rotate (.inl t) (.inr w)) (Sum.elim p q) := by
  have eq := star_paste l r u v
  have diff : ¬Orbit (s.paste d i j).r (.inl t) (.inr w) := by
    simp [eq,g,h,ne.symm]
  refine ⟨diff,?_⟩
  intro x y
  change Orbit (turn _ _ _) x y ↔ _
  rw [turn_cases (s.paste d i j).perm diff]
  simp only [eq]
  cases x <;> cases y <;> simp [g,h] <;> grind

end Reach.Wagner
