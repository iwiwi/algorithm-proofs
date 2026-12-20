module

public import Interval.DirectMachine

@[expose] public section

/-! Structural clocks for all recursive reads of the AVL pages.
A tick is one local recursive case, including its constant work. -/
namespace Interval.Direct

variable {τ : Domain}

def line (w : Params) := w.w+1

namespace Tick

def get (x : Point τ) : Rope τ → Nat
  | .run _ => 1
  | .node _ _ _ k l r => 1 + if x.lt k then get x l else get x r

def fromKey (x : Point τ) : Rope τ → Nat
  | .run _ => 1
  | .node _ _ _ k l r => 1 + if x.lt k then fromKey x l else fromKey x r

def untilKey (x : Point τ) : Rope τ → Nat
  | .run _ => 1
  | .node _ _ _ k l r => 1 + if x.lt k then untilKey x l else untilKey x r

def extract (p q : Point τ) : Rope τ → Nat
  | .run _ => 1
  | .node _ _ _ k l r => 1 + if q.lt k then extract p q l
      else if p.lt k then fromKey p l + untilKey q r else extract p q r

def seek (k : Nat) (z : Point τ) : Rope τ → Nat
  | .run _ => 1
  | .node _ _ _ y l r =>
    1 + if Rope.past k z (l.edge.getD ⟨0,y.prev⟩) then seek k z l else seek k z r

variable {X : Times τ} {a b : Nat} {F : Rope.Picture} {t : Rope τ}

theorem get_le (x : Point τ) (s : Rope.Shows X F a b t) : get x t ≤ t.height+1 := by
  induction s with
  | run => exact Nat.le_refl _
  | fork _ _ _ _ il ir =>
    simp only [Rope.fork,get,Rope.height_node]
    split <;> omega

theorem from_le (x : Point τ) (s : Rope.Shows X F a b t) : fromKey x t ≤ t.height+1 := by
  induction s with
  | run => exact Nat.le_refl _
  | fork _ _ _ _ il ir =>
    simp only [Rope.fork,fromKey,Rope.height_node]
    split <;> omega

theorem until_le (x : Point τ) (s : Rope.Shows X F a b t) : untilKey x t ≤ t.height+1 := by
  induction s with
  | run => exact Nat.le_refl _
  | fork _ _ _ _ il ir =>
    simp only [Rope.fork,untilKey,Rope.height_node]
    split <;> omega

theorem extract_le (p q : Point τ) (s : Rope.Shows X F a b t) :
    extract p q t ≤ 2*t.height+1 := by
  induction s with
  | run => exact Nat.le_refl _
  | fork _ L R _ il ir =>
    have := from_le p L
    have := until_le q R
    simp only [Rope.fork,extract,Rope.height_node]
    split
    · omega
    split <;> omega

theorem seek_le (k : Nat) (z : Point τ) (s : Rope.Shows X F a b t) :
    seek k z t ≤ t.height+1 := by
  induction s with
  | run => exact Nat.le_refl _
  | fork _ _ _ _ il ir =>
    simp only [Rope.fork,seek,Rope.height_node]
    split <;> omega

structure Bounded (w : Params) (t : Rope τ) : Prop where
  point : ∀ x, get x t ≤ 12*line w
  range : ∀ p q, extract p q t ≤ 24*line w
  inverse : ∀ k z, seek k z t ≤ 12*line w

theorem bound {w : Params} {x : Point τ} (world : World w X) (ok : x.Ok X)
    (s : Rope.Shows X F 0 (x.val X+1) t) : Bounded w t := by
  have h := s.height_bound (world.width ok).1
  unfold depth at h
  constructor
  · intro y; have := get_le y s; unfold line; omega
  · intro p q; have := extract_le p q s; unfold line; omega
  · intro k z; have := seek_le k z s; unfold line; omega

theorem bounded {w : Params} {x : Point τ} {p : Pool} {f : Fresh}
    {A : List Nat} {u : Table τ} (world : World w X) (ok : x.Ok X)
    (h : DataOK X (x.val X) p f A u) : Bounded w u.full ∧ Bounded w u.mask := by
  obtain ⟨⟨_,mask,_⟩,_,full,_⟩ := h
  exact ⟨bound world ok full, bound world ok mask⟩

end Tick
end Interval.Direct
