module

public import Diameter.Witness

@[expose] public section

namespace Diameter.Polygon.Disk
open Planar.QCircuit
open scoped Classical

variable {V D F : Type} (B : Disk V D F) {s : Set} {a b c d : Nat} {u v : F}

noncomputable def score (s : Set) (a b : Nat) :=
  around B.S.darts B.face (signal B.A (B.paint s a b))

theorem score_total (s : Set) (a b : Nat) : add B.S.faces.list (B.score s a b) = 0 :=
  cancel_faces B.S (signal_skew B.S.toValid (B.paint s a b))

theorem score_hit (ab : a < b) (ne : u ≠ B.out) :
    B.score s a b u ≠ 0 ↔ ∃ k, k ≠ a ∧ k ≠ b ∧ Bright B.A B.face (B.color s) u a b k := by
  rw [score,(B.inside u ne).detect]
  exact tricolor_iff (B.inside u ne) (by omega)

theorem rim_pair (ok : Within B.m s) (sa : s a) (sb : s b) (ab : a < b)
    (bounds : ∀ i, s i → a ≤ i ∧ i ≤ b) : B.links s a b := by
  have S : Live B.m s := ⟨ok,a,sa⟩
  have e := B.step S (show Consecutive s b a from ⟨sb,sa,.inr ⟨ab,bounds⟩⟩)
  exact ⟨S,ab,B.A.rev (B.entry a),e.2,by rw [Layout.End,B.S.dual]; exact e.1⟩

theorem jump (_ab : a < b) (x y : Nat) :
    Tint.jump (dye a b x) (dye a b y) ≠ 0 → (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  unfold dye
  split <;> split <;> try split <;> try split
  all_goals simp [Tint.jump] <;> omega

theorem at_rim (S : Live B.m s) (sa : s a) (sb : s b)
    (mid : ∃ i, a < i ∧ i < b ∧ s i) :
    B.score s a b B.out = if ∀ i, s i → a ≤ i ∧ i ≤ b then -1 else 0 := by
  obtain ⟨i,ai,ib,si⟩ := mid
  have ab : a < b := by omega
  have only (d : D) (hd : B.face d = B.out) (hit : signal B.A (B.paint s a b) d ≠ 0) :
      d = B.entry a ∧ ∀ i, s i → a ≤ i ∧ i ≤ b := by
    have pair := jump ab (B.color s (B.A.vertex d)) (B.color s (B.A.End d)) hit
    obtain ⟨eq,_,_,next⟩ := B.flip S _ hd (by omega)
    rcases next with ⟨lt,no⟩|⟨lt,yes⟩
    · have := no i si
      omega
    rcases pair with ⟨x,y⟩|⟨x,y⟩
    · omega
    rw [x,y] at yes
    exact ⟨eq.trans (congrArg _ y),yes⟩
  unfold score around
  rw [sum_single B.S.darts _ (B.entry a)]
  · rw [ite_eq_left (B.arc _ (S.1 _ sa)).1]
    split
    · rename_i bounds
      have h := B.step S (show Consecutive s b a from ⟨sb,sa,.inr ⟨ab,bounds⟩⟩)
      unfold signal paint
      rw [(dye_b (by omega : a ≠ b)).mpr h.1,dye_a.mpr h.2]
      rfl
    rename_i bad
    exact Classical.byContradiction (fun hit => bad (only _ (B.arc _ (S.1 _ sa)).1 hit).2)
  intro d ne
  split
  · rename_i hd
    exact Classical.byContradiction (fun hit => ne (only d hd hit).1)
  rfl

theorem another (s : Set) (a b : Nat) (u : F) (h : B.score s a b u ≠ 0) :
    ∃ v, v ≠ u ∧ B.score s a b v ≠ 0 := by
  apply Classical.byContradiction
  intro no
  have eq := sum_single B.S.faces (B.score s a b) u
    (fun v ne => Classical.byContradiction (fun hit => no ⟨v,ne,hit⟩))
  exact h (eq.symm.trans (B.score_total s a b))

end Diameter.Polygon.Disk
