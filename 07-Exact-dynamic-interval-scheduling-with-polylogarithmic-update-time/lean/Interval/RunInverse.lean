module

public import Interval.FindRun

@[expose] public section

namespace Interval.Direct
open Fast

abbrev Search (τ : Domain) := Nat → Point τ → Point τ

def First (X : Times τ) (f : Transition) (a b : Nat) (s : Search τ) : Prop :=
  ∀ k z, z.Low X → ¬ Beyond k (z.val X) (f a) → Beyond k (z.val X) (f b) →
    (s k z).Low X ∧ ∀ x, a ≤ x → x ≤ b →
      ((s k z).val X ≤ x ↔ Beyond k (z.val X) (f x))

namespace Rope

variable {τ : Domain}

def past (k : Nat) (z : Point τ) (v : Value τ) : Bool :=
  decide (v.count < k ∨ (v.count = k ∧ ¬v.last.lt z = true))

def seek (k : Nat) (z : Point τ) : Rope τ → Point τ → Point τ
  | .run none, a => if k = 0 ∧ a.lt z then z else a
  | .run (some _), a => a
  | .node _ _ _ y l r, a =>
    if past k z (l.edge.getD ⟨0,y.prev⟩) then seek k z l a else seek k z r y

def search (t : Rope τ) : Search τ := fun k z => seek k z t .bot

variable {X : Times τ} {k : Nat} {z a : Point τ} {t : Rope τ} {b B : Nat}
  {F : Picture} {f : Transition}

theorem past_iff {e : Tag τ} (s : Safe X e) (h : z.Low X) (w : a.Ok X) :
    past k z (e.getD ⟨0,a⟩) = true ↔
      Beyond k (z.val X) ((tagVal X e).getD ⟨0,a.val X⟩) := by
  have ok : (e.getD ⟨0,a⟩).last.Ok X := by
    cases e
    · exact w
    · exact s.2.low.ok
  rw [past, decide_eq_true_eq, Point.lt_iff ok h.ok, Nat.not_lt]
  cases e <;> rfl

theorem seek_spec {i : Nat} (s : Shows X F i b t)
    (low : a.Low X) (ax : a.val X = i) (target : z.Low X)
    (vals : ∀ x, i ≤ x → x < b → output F x = f x)
    (mono : ∀ x y, i ≤ x → x ≤ y → y < b →
      Beyond k (z.val X) (f x) → Beyond k (z.val X) (f y))
    (top : Beyond k (z.val X) (f (b-1))) :
    (seek k z t a).Low X ∧ i ≤ (seek k z t a).val X ∧
    ∀ x, i ≤ x → x < b → ((seek k z t a).val X ≤ x ↔ Beyond k (z.val X) (f x)) := by
  induction s generalizing a with
  | @run i b e ne safe same =>
    cases e with
    | none =>
      have id (x : Nat) (ix : i ≤ x) (xb : x < b) : f x = ⟨0,x⟩ := by
        rw [← vals x ix xb, output, ← same _ ix xb]; rfl
      simp only [seek, Point.lt_iff low.ok target.ok]
      split
      next yes =>
        refine ⟨target, by omega, ?_⟩
        intro x ix xb
        rw [id _ ix xb]; unfold Beyond; dsimp only; omega
      next no =>
        refine ⟨low, by omega, ?_⟩
        intro x ix xb
        rw [id _ ix xb]; unfold Beyond; dsimp only; omega
    | some v =>
      have fixed (x : Nat) (ix : i ≤ x) (xb : x < b) : f x = v.val X := by
        rw [← vals x ix xb, output, ← same _ ix xb]; rfl
      rw [fixed (b-1) (by omega) (by omega)] at top
      refine ⟨low, Nat.le_of_eq ax.symm, ?_⟩
      intro x ix xb
      rw [seek, fixed x ix xb]
      exact iff_of_true (by omega) top
  | @fork i b y l r key L R _ il ir =>
    have lo := L.lt
    have hi := R.lt
    obtain ⟨ok, eq⟩ := key.pred (by omega)
    have cut : y.prev.val X = y.val X - 1 := by omega
    have test : past k z (l.edge.getD ⟨0,y.prev⟩) = true ↔
        Beyond k (z.val X) (f (y.val X - 1)) := by
      rw [past_iff L.edge_ok.1 target ok, L.edge_ok.2, cut,
        ← vals _ (by omega) (by omega)]
      rfl
    simp only [fork, seek, test]
    split
    next yes =>
      obtain ⟨safe, left, ok⟩ := il low ax (fun x ix xy => vals x ix (by omega))
        (fun x w ix xw wy => mono x w ix xw (by omega)) yes
      refine ⟨safe, left, ?_⟩
      intro x ix xb
      by_cases xy : x < y.val X
      · exact ok x ix xy
      have head := (ok _ (by omega) (by omega)).mpr yes
      exact iff_of_true (by omega) (mono _ x (by omega) (by omega) xb yes)
    next no =>
      obtain ⟨safe, right, ok⟩ := ir key rfl (fun x yx xb => vals x (by omega) xb)
        (fun x w yx xw wb => mono x w (by omega) xw wb) top
      refine ⟨safe, by omega, ?_⟩
      intro x ix xb
      by_cases xy : x < y.val X
      · exact iff_of_false (by omega) fun h => no (mono x _ ix (by omega) (by omega) h)
      exact ok x (by omega) xb

theorem Full.first {i : Nat} (s : Full X B f t) (reg : Regular f B) (bb : b ≤ B) :
    First X f i b t.search := by
  intro k z target _ yes
  obtain ⟨F, page, val⟩ := s.rep
  have mono : ∀ x y, 0 ≤ x → x ≤ y → y < B+1 →
      Beyond k (z.val X) (f x) → Beyond k (z.val X) (f y) := by
    intro x y _ xy yb
    have band := reg xy (by omega)
    unfold Band at band
    unfold Beyond
    omega
  have h := seek_spec page (a := .bot) True.intro rfl target
    (fun x _ xb => val x (by omega)) mono (mono b _ (Nat.zero_le _) (by omega) (by omega) yes)
  exact ⟨h.1, fun x _ xb => h.2.2 x (Nat.zero_le _) (by omega)⟩

end Rope
end Interval.Direct
