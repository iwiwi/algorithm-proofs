module

public import Interval.FastCharge

@[expose] public section

/-!
Each version has an end trie of full transitions and a separate end trie
of marks. When a batch is empty in a subtree we can point directly to
the corresponding full index in the preceding version, clearing the marks.
-/
namespace Interval.Fast

inductive Atlas where
  | empty
  | one (grid : Grid)
  | pair (grid : Grid) (left right : Atlas)
deriving Inhabited, Repr

def Atlas.top : Atlas → Grid
  | .empty => .flat none
  | .one g | .pair g .. => g

def Atlas.left : Atlas → Atlas
  | .pair _ l _ => l
  | _ => .empty

def Atlas.right : Atlas → Atlas
  | .pair _ _ r => r
  | _ => .empty

structure Book where
  mask : Atlas
  full : Atlas
deriving Inhabited, Repr

def Book.top (u : Book) : Sheets := ⟨u.mask.top, u.full.top⟩
def Book.left (u : Book) : Book := ⟨u.mask.left, u.full.left⟩
def Book.right (u : Book) : Book := ⟨u.mask.right, u.full.right⟩

def Book.pair (v : Sheets) (l r : Book) : Book :=
  ⟨.pair v.mask l.mask r.mask, .pair v.full l.full r.full⟩

def Book.single (v : Sheets) : Book := ⟨.one v.mask, .one v.full⟩
def reuse (s : Atlas) : Book := ⟨.empty, s⟩

def Index (d a : Nat) : Nat → Pool → Atlas → Prop
  | 0, p, s => s.top.FitsGrid d (limit d a) (scan p)
  | h+1, p, s =>
    let m := a + 2^h
    s.top.FitsGrid d (limit d a) (scan p) ∧
      Index d a h (low d m p) s.left ∧ Index d m h (high d m p) s.right

def Layer (d a : Nat) : Nat → Pool → Fresh → Book → List Nat → Nat → Prop
  | 0, p, f, z, A, c =>
    Anchored d a A ∧ DataOK d (limit d a) p f A z.top ∧ c = bank (limit d a) p A
  | h+1, p, f, z, A, c =>
    let m := a + 2^h
    Anchored d a A ∧ DataOK d (limit d a) p f A z.top ∧
      ∃ L R cl cr,
        Layer d a h (low d m p) f z.left L cl ∧
        Layer d m h (high d m p) f z.right R cr ∧
        A = L ++ R ∧ c = cl + cr + bank (limit d a) p A

variable {d a h c : Nat} {p : Pool} {f : Fresh} {A : List Nat} {s : Atlas} {z : Book}

theorem Index.root (e : Index d a h p s) : s.top.FitsGrid d (limit d a) (scan p) := by
  cases h with
  | zero => exact e
  | succ => exact e.1

theorem Index.left (e : Index d a (h+1) p s) :
    Index d a h (low d (a+2^h) p) s.left := e.2.1

theorem Index.right (e : Index d a (h+1) p s) :
    Index d (a+2^h) h (high d (a+2^h) p) s.right := e.2.2

theorem Index.empty (d a h : Nat) : Index d a h [] .empty := by
  induction h generalizing a with
  | zero => exact Grid.empty_fits ..
  | succ h ih => exact ⟨Grid.empty_fits .., ih a, ih (a+2^h)⟩

theorem Layer.above (e : Layer d a h p f z A c) : Anchored d a A := by
  cases h <;> exact e.1

theorem Layer.data (e : Layer d a h p f z A c) :
    DataOK d (limit d a) p f A z.top := by
  cases h <;> exact e.2.1

theorem Layer.index (e : Layer d a h p f z A c) : Index d a h p z.full := by
  induction h generalizing a p z A c with
  | zero => exact e.data.full
  | succ h ih =>
    have read := e.data.full
    obtain ⟨_, _, l, r, cl, cr, le, re, _, _⟩ := e
    exact ⟨read, ih le, ih re⟩

theorem same_base (no : batchOf f p = []) : baseOf f p = p := by
  apply List.filter_eq_self.mpr
  intro i hi
  cases h : f i with
  | false => rfl
  | true =>
    have bad : i ∈ batchOf f p := List.mem_filter.mpr ⟨hi, h⟩
    rw [no] at bad
    contradiction

theorem trivial_layer (no : batchOf f p = []) (base : Index d a h (baseOf f p) s) :
    Layer d a h p f (reuse s) [] 0 := by
  induction h generalizing a p s with
  | zero =>
    rw [same_base no] at base
    exact ⟨by simp [Anchored], ⟨Marks.empty _ _ no, base.root⟩, (no_bank ..).symm⟩
  | succ h ih =>
    have l : batchOf f (low d (a+2^h) p) = [] := by rw [← batch_low, no]; rfl
    have r : batchOf f (high d (a+2^h) p) = [] := by rw [← batch_high, no]; rfl
    have il := base.left
    have ir := base.right
    rw [base_low] at il
    rw [base_high] at ir
    rw [same_base no] at base
    exact ⟨by simp [Anchored], ⟨Marks.empty _ _ no, base.root⟩, [], [], 0, 0,
      ih l il, ih r ir, rfl, by simp [no_bank]⟩

def makeTest (d a h : Nat) (l r : Book) : DecideRange :=
  joinTest d (limit d a) (limit d (a+2^h)) l.top r.top

theorem combine_facts {l r : Book} {L R : List Nat} {cl cr : Nat}
    (zone : Zone d a (h+1) p)
    (le : Layer d a h (low d (a+2^h) p) f l L cl)
    (re : Layer d (a+2^h) h (high d (a+2^h) p) f r R cr) :
    Combine d (limit d a) (limit d (a+2^h)) (low d (a+2^h) p)
      (high d (a+2^h) p) f L R l.top r.top := by
  refine ⟨limit_mono d (Nat.le_add_right ..), zone.hi.width, zone.lo.ends, re.above,
    zone.lo.regular, zone.hi.regular, ?_, le.data, re.data⟩
  rw [zone.order.parts]
  exact zone.regular

end Interval.Fast
