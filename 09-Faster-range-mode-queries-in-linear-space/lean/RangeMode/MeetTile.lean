module

public import RangeMode.MeetBuffers

@[expose] public section

namespace RangeMode.Meet
open Probe Packed Thin Digits Deep Fringe Ladder

namespace Shape

def first (p : Shape) (l : Items) (s : Nat) :=
  Sift.initial (p.shape 0) (l.live p s)
def room (p : Shape) := 4 * p.n 0
def layers (p : Shape) := storage p.depth p.part
def words (p : Shape) :=
  p.layers + ((p.shape p.depth).cells + (p.P + p.room))

def write (p : Shape) (l : Items) (s : Nat) : Mem :=
  append p.layers (assemble p.depth p.part (p.content l s))
    (append (p.shape p.depth).cells (p.shape p.depth).table
      (append p.P (fun u => l.key (l.inv p s u)) (Sift.write (p.n 0) (p.first l s))))

def tailAt (p : Shape) (a : Mem) := view a p.layers
def keyAt (p : Shape) (a : Mem) (u : Nat) :=
  (view (p.tailAt a) (p.shape p.depth).cells u).toNat
def start (p : Shape) (a : Mem) :=
  Sift.read (p.n 0) (view (view (p.tailAt a) (p.shape p.depth).cells) p.P)

def wires (p : Shape) (a b : Mem) : Sift.Wires where
  tab := atIndex p.depth a
  left := fun i => view (atIndex p.depth a i) (p.stage i).cells
  right := fun i => p.joint (atIndex p.depth a i) (atIndex p.depth b i) i
  last := p.tailAt a

theorem link {p : Shape} {l r : Items} {s : Nat} {a b : Mem}
    (ha : Agrees p.words a (p.write l s)) (hb : Agrees p.words b (p.write r s)) :
    p.circuit.Ready (p.wires a b) (l.input r p s) :=
  ⟨fun _ hi => ready hi (index_ok (left_part ha) hi) (index_ok (left_part hb) hi),
    left_part (right_part ha)⟩

theorem first_space (p : Shape) (l : Items) (s : Nat) :
    Sift.used (p.n 0) (p.first l s) ≤ p.room := by
  have ht := Sift.size_bound (Sift.initial_ok (p.shape 0) (p.n 0) (l.live p s))
  have hn : (p.shape 0).n = (p.shape 0).a := by
    change p.t*2^0=2^(p.r-Ladder.half 0)
    simp [Ladder.half,t]
  rw [hn] at ht
  have hi := Subset.weight_bound (p.n 0*(p.shape 0).a) (l.live p s)
  apply Nat.le_of_mul_le_mul_right _ (p.shape 0).ha
  rw [room,first,Nat.mul_assoc]
  rw [Nat.mul_assoc] at ht
  omega

theorem start_ok {p : Shape} {l : Items} {s : Nat} {a : Mem}
    (ha : Agrees p.words a (p.write l s)) :
    Sift.Fits (p.shape 0) (p.n 0) (l.live p s) (p.start a).val ∧
    (p.start a).time ≤ 64*p.room := by
  obtain ⟨hh,ht⟩ := Sift.read_ok (w := p.first l s) (n := p.n 0)
    (fun i hi => right_part (right_part (right_part ha)) i (Nat.lt_of_lt_of_le hi (p.first_space _ _)))
  refine ⟨?_,Nat.le_trans ht (Nat.mul_le_mul_left _ (p.first_space _ _))⟩
  intro i hi
  rw [start,tailAt,hh i hi]
  exact Sift.initial_ok _ _ _ _ hi

end Shape

end RangeMode.Meet
