module

public import Interval.Zone

@[expose] public section

/-!
A patch is a sparse end trie whose pages override a preceding prefix.
The newest end trie is at the head of the stack. Spatial descent maps a
projection over the stack, with no scan of a large base collection.
-/
namespace Interval

inductive Patch
  | empty
  | one (t : Page)
  | pair (t : Page) (left right : Patch)
deriving Inhabited, Repr

namespace Patch

def top : Patch → Page
  | .empty => .flat none
  | .one p | .pair p .. => p

def left : Patch → Patch
  | .pair _ l _ => l
  | _ => .empty

def right : Patch → Patch
  | .pair _ _ r => r
  | _ => .empty

end Patch

abbrev Stack := List Patch
def sl (s : Stack) : Stack := s.map Patch.left
def sr (s : Stack) : Stack := s.map Patch.right

def peek (B : Nat) (s : Stack) (x : Nat) : Out :=
  match s with
  | [] => ⟨0, x⟩
  | z :: zs =>
    match z.top.get 0 B x with
    | none => peek B zs x
    | some o => o

theorem peek_cons (B : Nat) (s : Stack) (z : Patch) (x : Nat) :
    peek B (z :: s) x = (z.top.get 0 B x).getD (peek B s x) := by
  rw [peek]
  cases z.top.get 0 B x <;> rfl

def Reads (d a : Nat) (p : Pool) (s : Stack) : Prop :=
  ∀ x, x ≤ limit d a → peek (limit d a) s x = scan p x

def Index (d a : Nat) : Nat → Pool → Stack → Prop
  | 0, p, s => Reads d a p s
  | h+1, p, s =>
    let m := a + 2^h
    Reads d a p s ∧ Index d a h (low d m p) (sl s) ∧ Index d m h (high d m p) (sr s)

def Anchored (d a : Nat) (A : List Nat) := ∀ v ∈ A, limit d a ≤ v

def Layer (d a : Nat) : Nat → Pool → Fresh → Patch → List Nat → Nat → Prop
  | 0, p, f, z, A, c =>
    Anchored d a A ∧ Overlay (limit d a) p f A z.top ∧ c = credit d (limit d a) p A
  | h+1, p, f, z, A, c =>
    let m := a + 2^h
    Anchored d a A ∧ Overlay (limit d a) p f A z.top ∧
      ∃ L R cl cr,
        Layer d a h (low d m p) f z.left L cl ∧
        Layer d m h (high d m p) f z.right R cr ∧
        A = L ++ R ∧ c = cl + cr + credit d (limit d a) p A

variable {d a h c : Nat} {p : Pool} {f : Fresh} {A : List Nat} {s : Stack} {z : Patch}

theorem Index.root (e : Index d a h p s) : Reads d a p s := by
  cases h with
  | zero => exact e
  | succ => exact e.1

theorem Index.left (e : Index d a (h+1) p s) :
    Index d a h (low d (a+2^h) p) (sl s) := e.2.1

theorem Index.right (e : Index d a (h+1) p s) :
    Index d (a+2^h) h (high d (a+2^h) p) (sr s) := e.2.2

theorem Index.nil (d a h : Nat) : Index d a h [] [] := by
  induction h generalizing a with
  | zero => exact fun _ _ => rfl
  | succ h ih => exact ⟨fun _ _ => rfl, ih a, ih (a+2^h)⟩

theorem Layer.above (e : Layer d a h p f z A c) : Anchored d a A := by
  cases h <;> exact e.1

theorem Layer.overlay (e : Layer d a h p f z A c) :
    Overlay (limit d a) p f A z.top := by
  cases h <;> exact e.2.1

theorem Layer.trivial_layer (d a h : Nat) (no : batchOf f p = []) :
    Layer d a h p f .empty [] 0 := by
  induction h generalizing a p with
  | zero => exact ⟨by simp [Anchored], Overlay.empty _ no, (no_credit ..).symm⟩
  | succ h ih =>
    have l : batchOf f (low d (a+2^h) p) = [] := by rw [← batch_low, no]; rfl
    have r : batchOf f (high d (a+2^h) p) = [] := by rw [← batch_high, no]; rfl
    exact ⟨by simp [Anchored], Overlay.empty _ no, [], [], 0, 0,
      ih a l, ih (a+2^h) r, rfl, by simp [no_credit]⟩

theorem Layer.read (e : Layer d a h p f z A c) (base : Index d a h (baseOf f p) s) :
    Reads d a p (z :: s) := by
  intro x xb
  rw [peek_cons]
  exact e.overlay.read xb (base.root x xb)

theorem Layer.stack (e : Layer d a h p f z A c) (base : Index d a h (baseOf f p) s) :
    Index d a h p (z :: s) := by
  induction h generalizing a p z s A c with
  | zero => exact e.read base
  | succ h ih =>
    have read := e.read base
    obtain ⟨_, _, l, r, cl, cr, le, re, _, _⟩ := e
    have il := base.left
    have ir := base.right
    rw [base_low] at il
    rw [base_high] at ir
    exact ⟨read, ih le il, ih re ir⟩

theorem anchored_append {b : Nat} {L R : List Nat} (ab : a ≤ b)
    (l : Anchored d a L) (r : Anchored d b R) : Anchored d a (L ++ R) := by
  intro x hx
  rcases List.mem_append.mp hx with m | m
  · exact l x m
  · exact Nat.le_trans (limit_mono d ab) (r x m)

def makeTest (d a h : Nat) (s : Stack) (l r : Patch) : Test :=
  let b := limit d a
  let c := limit d (a+2^h)
  composeTest b c l.top r.top (peek b (l :: sl s)) (peek c (r :: sr s))

theorem Zone.joinFacts {l r : Patch} {L R : List Nat} {cl cr : Nat}
    (zone : Zone d a (h+1) p)
    (base : Index d a (h+1) (baseOf f p) s)
    (le : Layer d a h (low d (a+2^h) p) f l L cl)
    (re : Layer d (a+2^h) h (high d (a+2^h) p) f r R cr) :
    JoinFacts (limit d a) (limit d (a+2^h)) (low d (a+2^h) p)
      (high d (a+2^h) p) f L R l.top r.top
      (peek (limit d a) (l :: sl s)) (peek (limit d (a+2^h)) (r :: sr s)) := by
  have il := base.left
  have ir := base.right
  rw [base_low] at il
  rw [base_high] at ir
  refine ⟨limit_mono d (Nat.le_add_right ..), zone.lo.ends, re.above, zone.lo.regular,
    zone.hi.regular, ?_, le.overlay, re.overlay, le.read il, re.read ir⟩
  rw [zone.order.parts]
  exact zone.regular

end Interval
