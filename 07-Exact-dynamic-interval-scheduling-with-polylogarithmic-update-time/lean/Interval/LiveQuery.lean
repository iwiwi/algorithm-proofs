module

public import Interval.LiveFirst

@[expose] public section

namespace Interval.Live
open Direct
open Retention Fast
variable {τ : Domain}


def explicitMap (p : Pool) (x : Nat) := packed (scan p x)

def shadow (p : Pool) (x : Nat) := Rope.output (explicitMap p) x

def Full (X : Times τ) (B : Nat) (p : Pool) (t : Rope τ) :=
  Rope.Shows X (explicitMap p) 0 (B+1) t

variable {X : Times τ} {a b B k : Nat} {p : Pool} {t : Rope τ}
  {s : Locator τ} {x z : Point τ}

theorem shadow_eq (p : Pool) (x : Nat) :
    shadow p x = if (scan p x).count < 2 then ⟨0,x⟩ else scan p x := by
  unfold shadow Rope.output explicitMap packed
  split <;> rfl

theorem Full.raw (h : Full X B p t) : Rope.Full X B (shadow p) t :=
  ⟨explicitMap p,h,fun _ _ => rfl⟩

def get (t : Rope τ) (s : Locator τ) (x : Point τ) : Value τ :=
  match Rope.get x t with
  | some v => v
  | none => s.lookup x

def getCost (t : Rope τ) (s : Locator τ) (x : Point τ) : Nat :=
  Tick.get x t + (if (Rope.get x t).isSome then 0 else (s.find x).2)

theorem Full.get_ok (h : Full X B p t) (index : Locator.Holds X false p s)
    (ok : x.Ok X) (xb : x.val X ≤ B) :
    Direct.Represents X x (get t s x) (scan p (x.val X)) := by
  obtain ⟨safe,eq⟩ := Rope.Shows.get_ok h ok (Nat.zero_le _) (by omega)
  rw [get]
  cases m : Rope.get x t with
  | none =>
    rw [m,tagVal,Option.map_none,explicitMap] at eq
    have small : (scan p (x.val X)).count < 2 := by
      unfold packed at eq; split at eq <;> simp_all
    have v := index.lookup_ok ok
    rwa [first_exact small] at v
  | some v =>
    rw [m,Safe] at safe
    rw [m,tagVal,Option.map_some,explicitMap,packed] at eq
    split at eq
    · contradiction
    exact ⟨Option.some.inj eq, safe.2.low.ok, fun e =>
      False.elim ((Nat.ne_of_gt safe.1) e),fun _ => safe.2⟩

def search (t : Rope τ) (s : Locator τ) : Direct.Search τ := fun k z =>
  if 2 ≤ k then t.search k z
  else later (t.search 1 .bot) (s.tailSearch k z)

def searchCost (t : Rope τ) (s : Locator τ) (k : Nat) (z : Point τ) : Nat :=
  if 2 ≤ k then Tick.seek k z t
  else Tick.seek 1 .bot t + (if k = 0 then 1 else (s.before z).2)

theorem Full.threshold (h : Full X B p t) (reg : Regular (scan p) B)
    (ok : z.Low X) (range : 2 ≤ k ∨ k = 1 ∧ z.val X = 0)
    (bb : b ≤ B) (hit : Beyond k (z.val X) (scan p b)) :
    (t.search k z).Low X ∧ ∀ x, x ≤ B →
      ((t.search k z).val X ≤ x ↔ Beyond k (z.val X) (scan p x)) := by
  have eq (x : Nat) : Beyond k (z.val X) (shadow p x) ↔ Beyond k (z.val X) (scan p x) := by
    rw [shadow_eq]; split
    · unfold Beyond; dsimp; omega
    · rfl
  have mono : ∀ x y, 0 ≤ x → x ≤ y → y < B+1 →
      Beyond k (z.val X) (shadow p x) → Beyond k (z.val X) (shadow p y) := by
    intro x y _ xy yb
    rw [eq,eq]
    have band := reg xy (by omega)
    unfold Band at band
    unfold Beyond
    omega
  have atTop : Beyond k (z.val X) (shadow p (B+1-1)) :=
    mono b _ (Nat.zero_le _) (by omega) (by omega) ((eq _).mpr hit)
  have got := Rope.seek_spec h (a := .bot) True.intro rfl ok
    (fun _ _ _ => rfl) mono atTop
  exact ⟨got.1,fun x xb => (got.2.2 x (Nat.zero_le _) (by omega)).trans (eq x)⟩

theorem Full.tag (h : Full X B p t) (reg : Regular (scan p) B)
    (bb : b ≤ B) (low : (scan p b).count < 2) :
    (t.search 1 .bot).Low X ∧ ∀ x, x ≤ B →
      ((t.search 1 .bot).val X ≤ x ↔ (scan p x).count < 2) := by
  have goal (x : Nat) : Beyond 1 ((Point.bot (τ:=τ)).val X) (scan p x) ↔
      (scan p x).count < 2 := by rw [Point.val]; unfold Beyond; omega
  have got := h.threshold (z:=.bot) (k:=1) reg True.intro (.inr ⟨rfl,rfl⟩) bb ((goal _).mpr low)
  exact ⟨got.1,fun x xb => (got.2 x xb).trans (goal x)⟩

theorem Full.first (h : Full X B p t) (index : Locator.Holds X false p s)
    (ord : Sorted p) (reg : Regular (scan p) B) (bb : b ≤ B) :
    First X (scan p) a b (search t s) := by
  intro k z ok _ hit
  rw [search]
  split
  next big =>
    have found := h.threshold reg ok (.inl big) bb hit
    exact ⟨found.1, fun x _ xb => found.2 _ (Nat.le_trans xb bb)⟩
  next small =>
    have top := h.tag reg bb (by unfold Beyond at hit; omega)
    have tail := index.suffix ord (by omega : k ≤ 1) ok
    have mx := later_ok top.1 tail.1
    refine ⟨mx.1,fun x _ xb => ?_⟩
    rw [mx.2,Nat.max_le,top.2 _ (Nat.le_trans xb bb),tail.2]
    by_cases low : (scan p x).count < 2
    · rw [first_exact low,and_iff_right low]
    · exact iff_of_false (fun r => low r.1) (by unfold Beyond; omega)

/-- Old revisions have no old locator. All inverse arguments at
positive explicit counts work on the clipped transition directly. -/
theorem Full.old_first (h : Full X B p t) (reg : Regular (scan p) B)
    (bb : b ≤ B) (hi : 2 ≤ (scan p b).count) :
    First X (scan p) a b t.search := by
  intro k z ok _ hit
  by_cases big : 2 ≤ k
  · have found := h.threshold reg ok (.inl big) bb hit
    exact ⟨found.1, fun x _ xb => found.2 _ (Nat.le_trans xb bb)⟩
  unfold Beyond at hit; omega

structure Cheap (w : Params) (t : Rope τ) (s : Locator τ) : Prop where
  avl : Tick.Bounded w t
  path : s.depth ≤ Direct.height w.w

variable {w : Params}

theorem Cheap.inspections (h : Cheap w t s) (x : Point τ) :
    getCost t s x ≤ 20*line w := by
  have := h.avl.point x
  have path := h.path
  have := Locator.find_time s x
  unfold getCost
  unfold Direct.height at path
  unfold line at *
  split <;> omega

theorem Cheap.inverse (h : Cheap w t s) (k : Nat) (z : Point τ) :
    searchCost t s k z ≤ 20*line w := by
  have := h.avl.inverse k z
  have := h.avl.inverse 1 .bot
  have path := h.path
  have := Locator.before_time s z
  unfold Direct.height at path
  unfold searchCost
  unfold line at *
  split
  · omega
  split <;> omega

end Interval.Live
