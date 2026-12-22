module
public import Planar.QPlant

@[expose] public section

namespace Planar.QMinimum
open Tree Cache Planar.Credit

variable {d : Score} {n m a b i j h H : Nat} {u v : Nat → Int} {A B : Set}
    {x : Heap}

def Cache.nodes : Cache → Nat
  | .clear | .one .. => 1
  | .fork _ l r => l.nodes+r.nodes+1

theorem Cache.Ready.size {f : Owners} {t : Tree} {w : Cache}
    (p : Ready d f a b t w) : w.nodes ≤ 2*(b-a)+1 := by
  have wide : ∀ {a b t w}, Ready d f a b t w → a < b → w.nodes+1 ≤ 2*(b-a) := by
    intro a b t w e
    induction e with
    | clear | one => intro;rw [nodes];omega
    | fork _ _ _ _ u v =>
      intro
      have := u (by omega)
      have := v (by omega)
      rw [nodes];omega
  by_cases pos : a < b
  · have := wide p pos;omega
  cases p <;> rw [nodes] <;> omega

theorem Tree.Built.nodes {t : Tree} (p : Built d m t a b) : t.width ≤ 2*(b-a)+1 := by
  by_cases pos : a < b
  · have := p.wide pos;omega
  cases p <;> rw [width] <;> omega

namespace Heap

def storage (x : Heap) := x.rows.width + x.cols.width + x.memo.nodes

theorem Correct.storage (p : Correct d u n m A B x) : x.storage ≤ 2*n+4*m+3 := by
  have := p.horiz.nodes;have := p.vert.nodes;have := p.cache.size
  unfold Heap.storage;omega

def all (m : Nat) : Set := fun k => k < m

def start (d : Score) (n m : Nat) :=
  Heap.mk .void (plant (transpose d) n (fun _ => true) (m.log2+1) 0 m) .clear

theorem initial (M : Monge d n m) (u : Nat → Int) :
    Correct d u n m empty (all m) (start d n m) := by
  have q := planted M.transpose (Nat.le_refl _) (deep m) (fun _ => true)
  exact ⟨.void _ _,q.1,.clear (fun _ _ => rfl),fun i => Iff.rfl,
    fun j => (q.2 j).trans (by simp [all])⟩

def setupCost (d : Score) (n m : Nat) :=
  2 + seedCost (transpose d) n (fun _ => true) (m.log2+1) 0 m

def insertCost (d : Score) (v : Nat → Int) (n m i : Nat) (x : Heap) :=
  let e := add d v
  let t := change e m i true (n.log2+1) 0 n x.rows
  1 + total (weight e m) (merges e m i true (n.log2+1) 0 n x.rows) +
    t.cutCost m i + t.cutCost m (i+1) +
    cost (t.beginAt m i) (t.endAt m i) (some i) (m.log2+1) 0 m x.cols x.cols x.memo

def eraseCost (d : Score) (n m j : Nat) (x : Heap) :=
  let e := transpose d
  let t := change e n j false (m.log2+1) 0 m x.cols
  1 + total (weight e n) (merges e n j false (m.log2+1) 0 m x.cols) +
    cost j (j+1) none (m.log2+1) 0 m x.cols t x.memo

def toll (H : Nat) := H*(H+H+3)+1
def rate (H : Nat) := 4 + H*(toll H+1) + H*(H+1) + H*(H+1) + cap H

theorem charge (a : n.log2+1 ≤ H) (b : m.log2+1 ≤ H) : joinRate m (n.log2+1) ≤ toll H :=
  Nat.succ_le_succ (Nat.mul_le_mul b (by omega : n.log2+1+(n.log2+1)+3 ≤ H+H+3))

theorem high (le : h ≤ H) : cap h ≤ cap H :=
  Nat.mul_le_mul (by omega : 4*h+1 ≤ 4*H+1)
    (by unfold budget;omega : budget h ≤ budget H)

theorem rate_le (h : 0 < H) : toll H+4 ≤ rate H := by
  have z := Nat.mul_le_mul_right (toll H+1) (show 1 ≤ H from h)
  rw [Nat.one_mul] at z
  unfold rate;omega

theorem setup_bound (M : Monge d n m) (a : n.log2+1 ≤ H) (b : m.log2+1 ≤ H) :
    setupCost d n m ≤ (m+1)*rate H := by
  have z := grow M.transpose (Nat.le_refl _) (deep m) (fun _ => true)
  have w := Nat.mul_le_mul (show max (m-0) 1 ≤ m+1 by omega) (Nat.add_le_add_right (charge b a) 2)
  have e := Nat.mul_le_mul_left (m+1) (rate_le (H:=H) (by omega))
  have f := Nat.le_trans z w
  rw [Nat.mul_add] at e f
  unfold setupCost;omega

theorem Correct.insert_bound (p : Correct d u n m A B x) (M : Monge d n m)
    (a : n.log2+1 ≤ H) (b : m.log2+1 ≤ H)
    (hi : i < n) (fresh : ¬A i) (previous : ∀ k, k ≠ i → u k = v k) :
    insertCost d v n m i x ≤ rate H := by
  have same : Apart (add d u) (add d v) i m :=
    fun j ne k _ => congrArg (fun c => c + d j k) (previous j ne)
  have q := (p.insert M hi fresh previous).horiz
  have x₁ := p.horiz.trace (M.add v) same (Nat.zero_le _) hi (Nat.le_refl _) (deep n) true
  have x₂ := q.cut_bound (M.add v) i (h:=n.log2+1) (deep n)
  have x₃ := q.cut_bound (M.add v) (i+1) (h:=n.log2+1) (deep n)
  have tree := p.vert.tall (deep m)
  have mul := Nat.mul_le_mul a (Nat.succ_le_succ (charge a b))
  have lim := Nat.mul_le_mul b (Nat.succ_le_succ a)
  simp only [Nat.succ_eq_add_one] at mul lim
  unfold insertCost rate
  dsimp only
  refine Nat.add_le_add ?_ (Nat.le_trans (cost_bound tree tree) (high b))
  dsimp only [Heap.insert] at x₂ x₃
  omega

theorem Correct.erase_bound (p : Correct d u n m A B x) (M : Monge d n m)
    (a : n.log2+1 ≤ H) (b : m.log2+1 ≤ H) (hi : j < m) :
    eraseCost d n m j x ≤ rate H := by
  have t := (p.erase M hi).vert.tall (deep m)
  have x₁ := p.vert.trace M.transpose (Apart.self _ _ _) (Nat.zero_le _) hi
    (Nat.le_refl _) (deep m) false
  have mul := Nat.mul_le_mul b (Nat.succ_le_succ (charge b a))
  simp only [Nat.succ_eq_add_one] at mul
  unfold eraseCost rate
  dsimp only [Heap.erase] at t
  dsimp only
  refine Nat.add_le_add ?_ (Nat.le_trans (cost_bound (p.vert.tall (deep m)) t) (high b))
  omega

end Heap
end Planar.QMinimum
