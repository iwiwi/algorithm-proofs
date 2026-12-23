module

public import Diameter.Charge

@[expose] public section

namespace Diameter

open Planar.QCircuit
open scoped Classical

variable {V D F : Type} {A : Layout V D} {face : D → F}
  {n h f : Nat} {col : V → Tint} {out : F}

namespace Rim

variable (R : Rim A face col out) (b : (A.mirror face).Tree)

theorem off_up {d : D} (other : face d ≠ out) (no : ¬b.Up d) :
    R.bill b d = light (changes A col d) := by
  unfold light
  split
  · rename_i hit
    exact R.high b other hit no
  · rename_i miss
    simp [bill,miss]

theorem three_lower {d e g : D} (other : face d ≠ out) (ed : face e = face d)
    (gd : face g = face d) (de : d ≠ e) (dg : d ≠ g)
    (negative : R.bill b d < 0) (hit : changes A col e ∨ changes A col g) :
    0 ≤ R.bill b d + R.bill b e + R.bill b g ∧
    (changes A col e → changes A col g → 0 < R.bill b d + R.bill b e + R.bill b g) := by
  have step (q) (eq : face q = face d) (ne : d ≠ q) :
      0 ≤ R.bill b q ∧ (changes A col q → R.bill b q = 1) := by
    by_cases c : changes A col q
    · have := R.neighbor_high b other eq ne negative c
      omega
    · simp [bill,c]
  have := R.minimum b d
  obtain ⟨_,left⟩ := step e ed de
  obtain ⟨_,right⟩ := step g gd dg
  constructor
  · rcases hit with h | h
    · have := left h; omega
    · have := right h; omega
  intro he hg
  have := left he
  have := right hg
  omega

theorem interior {y : F} (t : Triangle A face y) (I : Index D h) (ne : y ≠ out) :
    0 ≤ around I face (R.bill b) y ∧
    (Tricolor A face col y → 0 < around I face (R.bill b) y) := by
  rw [t.sum]
  have nx : face t.x ≠ out := fun e => ne (t.fx.symm.trans e)
  have ny : face t.y ≠ out := fun e => ne (t.fy.symm.trans e)
  have nz : face t.z ≠ out := fun e => ne (t.fz.symm.trans e)
  have pair (d e g : D) (de : A.End d = A.vertex e) (eg : A.End e = A.vertex g)
      (gd : A.End g = A.vertex d) (o : face d ≠ out) (bad : R.bill b d < 0) :
      changes A col e ∨ changes A col g := by
    have hit := (R.low_negative b o bad).2
    unfold changes at *
    rw [de] at hit
    rw [eg,gd]
    by_cases h : col (A.vertex e) = col (A.vertex g)
    · exact .inr (fun eq => hit (h.trans eq).symm)
    exact .inl h
  by_cases x : R.bill b t.x < 0
  · have h := R.three_lower b nx (t.fy.trans t.fx.symm) (t.fz.trans t.fx.symm)
      t.xy t.xz x (pair _ _ _ t.dxy t.dyz t.dzx nx x)
    exact ⟨h.1,fun q => h.2 (q t.y t.fy) (q t.z t.fz)⟩
  by_cases y' : R.bill b t.y < 0
  · have h := R.three_lower b ny (t.fz.trans t.fy.symm) (t.fx.trans t.fy.symm)
      t.yz (Ne.symm t.xy) y' (pair _ _ _ t.dyz t.dzx t.dxy ny y')
    exact ⟨by omega,fun q => by have := h.2 (q t.z t.fz) (q t.x t.fx); omega⟩
  by_cases z : R.bill b t.z < 0
  · have h := R.three_lower b nz (t.fx.trans t.fz.symm) (t.fy.trans t.fz.symm)
      (Ne.symm t.xz) (Ne.symm t.yz) z (pair _ _ _ t.dzx t.dxy t.dyz nz z)
    exact ⟨by omega,fun q => by have := h.2 (q t.x t.fx) (q t.y t.fy); omega⟩
  refine ⟨by omega, fun tri => ?_⟩
  have hit : R.bill b t.x ≠ 0 := by
    unfold bill
    rw [ite_eq_left (tri t.x t.fx)]
    repeat' first | split | omega
  omega

theorem rest (I : Index F f) (p : F → Int) (out : F)
    (zero : add I.list p = 0) :
    add I.list (fun y => if y = out then 0 else p y) = -p out := by
  have eq : add I.list (fun y => if y = out then p y else 0) = p out := by
    rw [sum_single I _ out (fun d ne => by simp [ne])]
    simp
  have h := sum_ext I.list (p := fun y =>
    (if y = out then 0 else p y) + (if y = out then p y else 0)) (q := p)
    (by intro y _; split <;> simp)
  rw [add_plus,eq,zero] at h
  omega

include R in
theorem exists_tri (S : A.Sphere face n h f)
    (disk : ∀ y, y ≠ out → Triangle A face y) :
    ∃ y, y ≠ out ∧ Tricolor A face col y := by
  have total := rest S.faces _ out (cancel_faces S (signal_skew S.toValid col))
  rw [R.signal_out S.darts] at total
  apply Classical.byContradiction
  intro none
  have no (y) (ne : y ≠ out) : around S.darts face (signal A col) y = 0 :=
    Classical.byContradiction fun hit =>
      none ⟨y,ne,((disk y ne).detect _ _).mp hit⟩
  rw [add_zero] at total
  · omega
  intro y _
  split
  · rfl
  · exact no y (by assumption)

include R in
theorem unique_tri (S : A.Sphere face n h f)
    (disk : ∀ y, y ≠ out → Triangle A face y)
    (cells : ∀ i, A.Connected (fun x => col x = i)) :
    ∃ y, y ≠ out ∧ Tricolor A face col y ∧
      ∀ z, z ≠ out → Tricolor A face col z → z = y := by
  obtain ⟨y,ny,ty⟩ := R.exists_tri S disk
  refine ⟨y,ny,ty,fun z nz tz => ?_⟩
  obtain ⟨a,_,allowed,_⟩ := Layout.bfs S.toValid (R.spanning S.toValid cells)
    (R.symmetric S.toValid) (A.vertex R.ab)
  obtain ⟨dual,root,pair⟩ := Layout.coTree S a out
  let cost := around S.darts face (R.bill dual)
  let inner x := if x = out then 0 else cost x
  have total : add S.faces.list inner = 1 := by
    have t := rest S.faces _ out (cancel_faces S (R.bill_skew dual S.toValid pair allowed))
    rw [R.bill_out dual S.darts root] at t
    exact t
  have nonneg (x) : 0 ≤ inner x := by
    unfold inner
    split
    · exact Int.le_refl _
    · rename_i ne
      exact (R.interior dual (disk x ne) S.darts ne).1
  have positive (x) (ne : x ≠ out) (hit : Tricolor A face col x) :
      0 < inner x := by
    unfold inner
    rw [ite_eq_right ne]
    exact (R.interior dual (disk x ne) S.darts ne).2 hit
  apply Classical.byContradiction
  intro ne
  have := sum_strict_two S.faces inner nonneg ne (positive z nz tz) (positive y ny ty)
  omega

include R in
/-- The geometric side test. Its tree can be any primal tree for which
path sums can be evaluated quickly. It need not be the counting tree. -/
theorem triangle_search [DecidableEq V] (S : A.Sphere face n h f)
    (disk : ∀ y, y ≠ out → Triangle A face y)
    (cells : ∀ i, A.Connected (fun x => col x = i))
    {a : A.Tree} (pair : Layout.Pair a b) (root : b.root = out) :
    ∃ y, y ≠ out ∧ Tricolor A face col y ∧
      (∀ z, z ≠ out → Tricolor A face col z → z = y) ∧
      ∀ u, u ≠ out → (b.Under u y ↔
        residual A (treeSum a (signal A col)) (signal A col) (b.pick u) ≠ 0) := by
  obtain ⟨y,ny,ty,only⟩ := R.unique_tri S disk cells
  refine ⟨y,ny,ty,only,fun u ne => ?_⟩
  apply cotree_side S pair (signal_skew S.toValid col) (((disk y ny).detect _ _).mpr ty)
  · intro z nz zy
    have other : z ≠ out := root ▸ nz
    exact Classical.byContradiction fun hit =>
      zy (only z other (((disk z other).detect _ _).mp hit))
  · rwa [root]

end Rim
end Diameter
