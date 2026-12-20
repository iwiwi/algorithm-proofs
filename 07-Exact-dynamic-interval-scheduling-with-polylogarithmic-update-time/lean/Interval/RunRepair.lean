module

public import Interval.RunCuts

@[expose] public section

/-! Subcalls read the saved versions and only promise correctness on
their own ranges. The merge replaces the right suffix in one operation. -/
namespace Interval.Direct

open Rope Score

variable {τ : Domain}

structure Table (τ : Domain) where
  mask : Rope τ
  full : Rope τ
deriving Inhabited

def inheritBase (base : Rope τ) : Table τ := ⟨.run none, base⟩
def paint (v : Value τ) : Table τ := ⟨.run (some v), .run (some v)⟩

structure Done (X : Times τ) (B : Nat) (p : Pool) (f : Fresh) (A : List Nat)
    (a b : Nat) (u : Table τ) : Prop where
  mask : ∃ M, Shows X M 0 (B+1) u.mask ∧
    ∀ x, a ≤ x → x ≤ b → Label p f (imageOf p A) x (M x)
  full : ∃ F, Shows X F 0 (B+1) u.full ∧
    ∀ x, a ≤ x → x ≤ b → output F x = scan p x

abbrev DataOK (X : Times τ) (B : Nat) (p : Pool) (f : Fresh) (A : List Nat)
    (u : Table τ) := Done X B p f A 0 B u

variable {X : Times τ} {B a b : Nat} {p : Pool} {f : Fresh}
  {A : List Nat} {u v : Table τ} {base : Rope τ}

theorem Done.index (h : DataOK X B p f A u) : Full X B (scan p) u.full := by
  obtain ⟨F, ok, atPoint⟩ := h.full
  exact ⟨F, ok, fun x => atPoint x (Nat.zero_le _)⟩

theorem inherit_ok (src : Full X B (scan (baseOf f p)) base) (bb : b ≤ B)
    (clean : ∀ x, a ≤ x → x ≤ b → Clean p f x) :
    Done X B p f A a b (inheritBase base) := by
  obtain ⟨F, ok, same⟩ := src.rep
  exact ⟨⟨fun _ => none, .run (by omega) True.intro (fun _ _ _ => rfl), clean⟩,
    F, ok, fun x ax xb => (same x (by omega)).trans (clean x ax xb).drop⟩

theorem paint_ok {w : Value τ} (safe : Safe X (some w))
    (fixed : ∀ x, a ≤ x → x ≤ b → w.val X = scan p x)
    (mem : w.last.val X ∈ imageOf p A) : Done X B p f A a b (paint w) := by
  let F : Picture := fun _ => some (w.val X)
  have layer : Shows X F 0 (B+1) (.run (some w)) :=
    .run (by omega) safe (fun _ _ _ => rfl)
  exact ⟨⟨F, layer, fun x ax xb => ⟨fixed x ax xb, safe.1, mem⟩⟩, F, layer, fixed⟩

inductive Step (τ : Domain) where
  | use (z : Table τ)
  | cut (k : Point τ)

abbrev Test (τ : Domain) := Point τ → Point τ → Step τ

def Justified (X : Times τ) (B : Nat) (p : Pool) (f : Fresh) (A : List Nat)
    (why : Nat → Prop) (a b : Nat) : Step τ → Prop
  | .use z => Done X B p f A a b z
  | .cut k => Split X a b why k

def Correct (X : Times τ) (B : Nat) (p : Pool) (f : Fresh) (A : List Nat)
    (why : Nat → Prop) (test : Test τ) : Prop :=
  ∀ a b, a.Ok X → b.Ok X → a.val X ≤ b.val X → b.val X ≤ B →
    Justified X B p f A why (a.val X) (b.val X) (test a b)

structure Fix (τ : Domain) where
  table : Table τ
  visits : Nat
  gluing : Nat

def combine (k : Point τ) (l r : Fix τ) : Fix τ :=
  let m := glue k l.table.mask r.table.mask
  let g := glue k l.table.full r.table.full
  ⟨⟨m.tree,g.tree⟩, 1+l.visits+r.visits, m.steps+g.steps+l.gluing+r.gluing⟩

def repair (test : Test τ) : Nat → Point τ → Point τ → Fix τ
  | 0, _, _ => ⟨inheritBase (.run none),1,0⟩
  | n+1, a, b =>
    match test a b with
    | .use z => ⟨z,1,0⟩
    | .cut k => combine k (repair test n a k.prev) (repair test n k b)

def Repaired (X : Times τ) (B : Nat) (p : Pool) (f : Fresh) (A : List Nat)
    (why : Nat → Prop) (d a b : Nat) (z : Fix τ) : Prop :=
  Done X B p f A a b z.table ∧ z.visits ≤ 1 + 2*tally why a b ∧
    z.gluing ≤ 46*(d+1)*z.visits

variable {k : Point τ} {l r : Fix τ} {d : Nat} {why : Nat → Prop} {test : Test τ}

theorem combine_ok (w : B+1 < 2^d) (bb : b ≤ B) (cut : Split X a b why k)
    (left : Repaired X B p f A why d a (k.val X - 1) l)
    (right : Repaired X B p f A why d (k.val X) b r) :
    Repaired X B p f A why d a b (combine k l r) := by
  obtain ⟨low, ak, kb, cause⟩ := cut
  obtain ⟨⟨⟨M, ml, hl⟩, F, fl, el⟩, vl, gl⟩ := left
  obtain ⟨⟨⟨N, mr, hr⟩, G, fr, er⟩, vr, gr⟩ := right
  obtain ⟨mask, cm⟩ := glue_ok low ml mr (by omega) (by omega)
  obtain ⟨full, cf⟩ := glue_ok low fl fr (by omega) (by omega)
  refine ⟨⟨⟨_, mask, ?_⟩, _, full, ?_⟩, ?_, ?_⟩
  · intro x ax xb
    rw [blend]; split
    · exact hl _ ax (by omega)
    · exact hr _ (by omega) xb
  · intro x ax xb
    unfold output blend
    split
    · exact el _ ax (by omega)
    · exact er _ (by omega) xb
  · have count := Fast.use_cut (show a ≤ k.val X - 1 by omega)
      (show k.val X - 1 < b by omega) cause
    rw [show k.val X - 1 + 1 = k.val X by omega] at count
    simp only [combine]
    omega
  · have := ml.height_bound w
    have := mr.height_bound w
    have := fl.height_bound w
    have := fr.height_bound w
    simp only [combine]
    rw [Nat.mul_add _ _ r.visits, Nat.mul_add _ _ l.visits, Nat.mul_one]
    omega

theorem Correct.repair_ok (ok : Correct X B p f A why test) (w : B+1 < 2^d)
    {z t : Point τ} (sz : z.Ok X) (st : t.Ok X) (zt : z.val X ≤ t.val X)
    (tb : t.val X ≤ B) {n : Nat} (room : t.val X < z.val X + n) :
    Repaired X B p f A why d (z.val X) (t.val X) (repair test n z t) := by
  induction n generalizing z t with
  | zero => omega
  | succ n ih =>
    have h := ok z t sz st zt tb
    rw [repair]
    cases act : test z t <;> rw [act, Justified] at h
    case use u => exact ⟨h, Nat.le_add_right .., Nat.zero_le _⟩
    case cut y =>
      obtain ⟨low, zy, yt, why⟩ := h
      obtain ⟨pred, eq⟩ := low.pred (by omega)
      have left := ih sz pred (by omega) (by omega) (by omega)
      have right := ih low.ok st yt tb (by omega)
      rw [show y.prev.val X = y.val X - 1 by omega] at left
      exact combine_ok w tb ⟨low,zy,yt,why⟩ left right

end Interval.Direct
