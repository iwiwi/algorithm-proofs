module

public import RangeMode.ClipTile

@[expose] public section

namespace RangeMode.Clip
open Probe Packed Thin Digits Deep Fringe Ladder Meet

namespace Tile

def steps (p : Tile) := p.depth-p.d
theorem plus (p : Tile) : p.d+p.steps = p.depth := Nat.add_sub_of_le (Nat.le_of_lt p.before)
theorem valid {p : Tile} {i : Nat} (hi : i ≤ p.steps) : p.d+i ≤ p.depth := by
  have := p.plus; omega
theorem earlier {p : Tile} {i : Nat} (hi : i < p.steps) : p.d+i < p.depth := by
  have := p.plus; omega

def late (p : Tile) : Sift.Circuit where
  depth := p.steps
  n := fun i => p.n (p.d+i)
  U := p.P
  shape := fun i => p.shape (p.d+i)
  z := fun i => p.stage (p.d+i)
  before := fun _ _ => rfl
  after := fun _ _ => rfl
  step := fun _ hi => p.circuit.step _ (earlier hi)
  span := fun _ hi => p.circuit.span _ (valid hi)

def cables (p : Tile) (a b : Mem) : Sift.Wires :=
  let w := p.wires a b
  ⟨fun i => w.tab (p.d+i),fun i => w.left (p.d+i),fun i => w.right (p.d+i),w.last⟩

def test (p : Tile) (l r f : Items) (s : Nat) : Sift.Inputs :=
  let v := l.input r p.toShape s
  ⟨p.initial l f s,fun i => v.X (p.d+i),fun i => v.Y (p.d+i)⟩

theorem wire {p : Tile} {l r : Items} {s : Nat} {a b : Mem}
    (ha : Agrees p.words a (p.write l s)) (hb : Agrees p.words b (p.write r s)) (f : Items) :
    p.late.Ready (p.cables a b) (p.test l r f s) := by
  have hr := Shape.link ha hb
  refine ⟨fun i hi => hr.links _ (earlier hi),?_⟩
  change Agrees (p.shape (p.d+p.steps)).cells _ (p.shape (p.d+p.steps)).table
  rw [p.plus]; exact hr.last

theorem keeps {p : Tile} {l r f : Items} {s k : Nat}
    (hl : l.fits p.toShape) (hk : k < l.n) (he : r.has (l.token k)) (hf : f.has (l.token k)) :
    (p.test l r f s).keep p.steps (p.pos s l.token k) := by
  apply Sift.Inputs.retained
  · change l.live p.toShape s _ && f.find p.q s p.d (p.goal l s (p.pos s l.token k))
    rw [Items.live_eq s hl hk,projection l s (Nat.lt_of_lt_of_le hk hl.1)]
    obtain ⟨j,hj,hu⟩ := (f.exists_iff _).mp hf
    exact (f.exists_iff _).mpr ⟨j,hj,decide_eq_true (by simp only [Shape.val,of_decide_eq_true hu])⟩
  exact fun _ hi => Items.input_hit s hl hk he _ (earlier hi)

theorem active {p : Tile} {l r f : Items} {s u i : Nat}
    (h : (p.test l r f s).keep i u) : l.live p.toShape s u := by
  induction i with
  | zero => exact (Bool.and_eq_true_iff.mp h).1
  | succ i ih => exact ih (Bool.and_eq_true_iff.mp h).1

end Tile

end RangeMode.Clip
