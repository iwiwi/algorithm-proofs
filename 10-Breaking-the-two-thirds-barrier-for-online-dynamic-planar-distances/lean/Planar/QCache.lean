module
public import Planar.QLanding

@[expose] public section

namespace Planar.QMinimum

abbrev Cell := Nat × Nat
abbrev Owners := Nat → Option Nat

def value (d : Score) (x : Cell) := d x.1 x.2

def Offers (A : Set) (f : Owners) (x : Cell) := A x.2 ∧ f x.2 = some x.1

structure Least (d : Score) (A : Set) (f : Owners) (z : Option Cell) : Prop where
  sound : ∀ x, z = some x → Offers A f x
  least : ∀ x, Offers A f x → ∃ y, z = some y ∧ value d y ≤ value d x

def compareCells (d : Score) : Option Cell → Option Cell → Option Cell
  | none,y => y
  | x,none => x
  | some x,some y => if value d x ≤ value d y then some x else some y

inductive Cache where
  | clear
  | one (i : Nat) (top : Option Cell)
  | fork (top : Option Cell) (l r : Cache)
deriving Inhabited

namespace Cache
open Tree

def top : Cache → Option Cell
  | .clear => none
  | .one _ t | .fork t _ _ => t

def glue (d : Score) (l r : Cache) := fork (compareCells d l.top r.top) l r

def paint (t : Tree) : Option Nat → Cache
  | none => clear
  | some i => one i ((t.pick i).map fun j => (i,j))

def push (t : Tree) : Cache → Cache × Cache
  | .clear => (.clear,.clear)
  | .one i _ => (paint t.left (some i),paint t.right (some i))
  | .fork _ l r => (l,r)

/-- Only live columns constrain their recorded owner. -/
inductive Ready (d : Score) (f : Owners) : Nat → Nat → Tree → Cache → Prop where
  | clear {a b t} (free : ∀ k, t.rows k → f k = none) : Ready d f a b t Cache.clear
  | one {i a b t z} (fixed : ∀ k, t.rows k → f k = some i)
      (ok : Least d t.rows f z) : Ready d f a b t (.one i z)
  | fork {a b t l r z} (long : a+1 < b)
      (left : Ready d f a ((a+b)/2) t.left l)
      (right : Ready d f ((a+b)/2) b t.right r)
      (ok : Least d t.rows f z) : Ready d f a b t (.fork z l r)

variable {A B : Set} {d e : Score} {n m a b c i j k : Nat} {f g : Owners}
    {x y z : Option Cell} {l r w : Cache} {s t : Tree}

theorem free_least (h : ∀ k, A k → f k = none) : Least d A f none where
  sound _ u := by contradiction
  least p o := by have := h _ o.1;rw [o.2] at this;contradiction

theorem Ready.correct (h : Ready d f a b t w) : Least d t.rows f w.top := by
  cases h with
  | clear q => exact free_least q
  | one _ u | fork _ _ _ u => exact u

theorem compare_left (u : Least d A f x) (v : Least d B f y)
    (keep : ∀ p, y = some p → ∃ q, x = some q ∧ value d q ≤ value d p) :
    Least d (union A B) f x := by
  refine ⟨fun p s => ⟨.inl (u.sound _ s).1,(u.sound _ s).2⟩,?_⟩
  rintro p ⟨h|h,e⟩
  · exact u.least p ⟨h,e⟩
  · obtain ⟨q,k,c⟩ := v.least p ⟨h,e⟩
    obtain ⟨z,w,r⟩ := keep q k
    exact ⟨z,w,Int.le_trans r c⟩

theorem compare_right (u : Least d A f x) (v : Least d B f y)
    (keep : ∀ p, x = some p → ∃ q, y = some q ∧ value d q ≤ value d p) :
    Least d (union A B) f y := by
  have eq : union A B = union B A := funext fun _ => propext or_comm
  rw [eq]
  exact compare_left v u keep

theorem compare_ok (u : Least d A f x) (v : Least d B f y) :
    Least d (union A B) f (compareCells d x y) := by
  cases x with
  | none => rw [compareCells];exact compare_right u v (by intro _ h;contradiction)
  | some x =>
    cases y with
    | none => exact compare_left u v (by intro _ h;contradiction)
    | some y =>
      rw [compareCells]
      split
      · exact compare_left u v (by intro p e;cases e;exact ⟨_,rfl,by assumption⟩)
      · exact compare_right u v (by intro p e;cases e;exact ⟨_,rfl,by omega⟩)

theorem Ready.glue (tgood : Built (transpose d) n t a b) (long : a+1 < b)
    (u : Ready d f a ((a+b)/2) t.left l) (v : Ready d f ((a+b)/2) b t.right r) :
    Ready d f a b t (Cache.glue d l r) := by
  refine .fork long u v ?_
  have eq : t.rows = union t.left.rows t.right.rows := funext fun _ => propext (tgood.parts long)
  rw [eq]
  exact compare_ok u.correct v.correct

theorem picked_live (h : t.pick i = some j) : t.rows j := by
  induction t with
  | void => contradiction
  | tip a => exact (Option.some.inj h).symm
  | node c l r u v =>
    rw [pick] at h
    split at h
    · exact .inl (u h)
    · exact .inr (v h)

theorem painted (tgood : Built (transpose d) n t a b) (small : ∀ j, t.rows j → i < n)
    (fixed : ∀ k, t.rows k → f k = some i) :
    Ready d f a b t (paint t (some i)) := by
  apply Ready.one fixed
  by_cases live : ∃ j, t.rows j
  · obtain ⟨j,h⟩ := live
    have r := tgood.sound i (small j h)
    cases p : t.pick i with
    | none =>
      rw [p] at r
      exact free_least (fun j w => False.elim (r _ w))
    | some j =>
      rw [p] at r
      refine ⟨?_,?_⟩
      · intro z eq
        change some (i,j) = some z at eq
        cases eq
        exact ⟨r.1,fixed _ r.1⟩
      · rintro ⟨i',k⟩ ⟨h,e⟩
        have eq : i = i' := Option.some.inj ((fixed k h).symm.trans e)
        subst i'
        exact ⟨(i,j),rfl,(r.2 k h).le⟩
  · have z : t.pick i = none := by
      cases q : t.pick i with
      | none => rfl
      | some j => exact False.elim (live ⟨j,picked_live q⟩)
    rw [z]
    exact free_least (fun j q => False.elim (live ⟨j,q⟩))


def Fits (f : Owners) (n : Nat) := ∀ k i, f k = some i → i < n

theorem Ready.push (p : Ready d f a b t w) (u : Built (transpose d) n t a b)
    (long : a+1 < b) (fit : ∀ j, t.rows j → ∀ i, f j = some i → i < n) :
    Ready d f a ((a+b)/2) t.left (Cache.push t w).1 ∧
    Ready d f ((a+b)/2) b t.right (Cache.push t w).2 := by
  have l (j) : t.left.rows j → t.rows j := fun v => (u.parts long).mpr (.inl v)
  have r (j) : t.right.rows j → t.rows j := fun v => (u.parts long).mpr (.inr v)
  cases p with
  | clear h => exact ⟨.clear (fun j v => h _ (l j v)),.clear (fun j v => h _ (r j v))⟩
  | one h _ =>
    have b j q := fit j q _ (h j q)
    exact ⟨painted (u.left_part long) (fun k v => b _ (l k v)) (fun k v => h _ (l k v)),
      painted (u.right_part long) (fun k v => b _ (r k v)) (fun k v => h _ (r k v))⟩
  | fork _ a b => exact ⟨a,b⟩

end Cache
end Planar.QMinimum
