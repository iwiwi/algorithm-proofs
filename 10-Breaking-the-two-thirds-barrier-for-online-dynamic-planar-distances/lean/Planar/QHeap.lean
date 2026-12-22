module
public import Planar.QPatchCost

@[expose] public section

namespace Planar.QMinimum
open Tree Cache

structure Heap where
  rows : Tree
  cols : Tree
  memo : Cache
deriving Inhabited

def add (d : Score) (u : Nat → Int) : Score := fun i j => u i + d i j

variable {d : Score} {n m a b i j k h : Nat} {u v : Nat → Int} {A B : Set}
    {x y : Heap}

theorem Monge.add (M : Monge d n m) (u : Nat → Int) : Monge (add d u) n m := by
  intro i j k l t b s c
  have := M t b s c
  unfold QMinimum.add;omega

namespace Heap

def insert (d : Score) (v : Nat → Int) (n m i : Nat) (x : Heap) :=
  let e := add d v
  let t := change e m i true (n.log2+1) 0 n x.rows
  let w := patch e (t.beginAt m i) (t.endAt m i) (some i) (m.log2+1) 0 m x.cols x.cols x.memo
  Heap.mk t x.cols w

def erase (d : Score) (u : Nat → Int) (n m j : Nat) (x : Heap) :=
  let t := change (transpose d) n j false (m.log2+1) 0 m x.cols
  let w := patch (add d u) j (j+1) none (m.log2+1) 0 m x.cols t x.memo
  Heap.mk x.rows t w

structure Correct (d : Score) (u : Nat → Int) (n m : Nat) (A B : Set) (x : Heap) : Prop where
  horiz : Built (add d u) m x.rows 0 n
  vert : Built (transpose d) n x.cols 0 m
  cache : Ready (add d u) x.rows.pick 0 m x.cols x.memo
  row : ∀ i, x.rows.rows i ↔ A i
  col : ∀ j, x.cols.rows j ↔ B j

def top (x : Heap) := x.memo.top
def removed (B : Set) (j : Nat) : Set := fun k => k ≠ j ∧ B k
def added (A : Set) (i : Nat) : Set := fun k => k = i ∨ A k

theorem deep (n : Nat) : n-0 ≤ 2^(n.log2+1) := by simpa using Nat.le_of_lt (Nat.lt_log2_self (n:=n))

theorem Built.fits_pick {e : Score} {t : Tree} (g : Built e m t 0 n) :
    Fits t.pick n := fun _ _ h => (g.range _ (picked_live h)).2

theorem Correct.insert (p : Correct d u n m A B x) (M : Monge d n m)
    (a : i < n) (fresh : ¬A i) (previous : ∀ k, k ≠ i → u k = v k) :
    Correct d v n m (added A i) B (Heap.insert d v n m i x) := by
  let e := add d v
  let t := change e m i true (n.log2+1) 0 n x.rows
  have hold : ¬x.rows.rows i := fun q => fresh ((p.row i).mp q)
  have same : Apart (add d u) e i m := by
    intro j ne k _
    exact congrArg (fun a => a + d j k) (previous j ne)
  have q : Edit e m i true 0 n x.rows t :=
    p.horiz.edit (M.add v) same (Nat.zero_le _) a (Nat.le_refl _) (deep n) true
  have transfer : Ready e x.rows.pick 0 m x.cols x.memo := by
    refine p.cache.transfer (Built.offset p.vert u) ?_ (fun _ _ => rfl)
    intro j b k g
    have ne : k ≠ i := by intro h;subst k;exact hold (picked_live g)
    exact same k ne j (p.vert.range j b).2
  refine ⟨q.1,p.vert,?_,?_,p.col⟩
  · have ve := Built.offset p.vert v
    refine Ready.patch transfer ve ve (fun j _ => Built.fits_pick p.horiz j)
      (fun j _ => Built.fits_pick q.1 j) ?_ .same (deep m)
    intro j z
    have b := (p.vert.range _ z).2
    split
    · exact (q.1.found_row (M.add v) b).mp (by assumption)
    · exact q.outside p.horiz (M.add v) b hold same (by assumption)
  · intro j
    change t.rows j ↔ _
    rw [q.2,p.row,added]
    grind

theorem Correct.erase (p : Correct d u n m A B x) (M : Monge d n m) (c : j < m) :
    Correct d u n m A (removed B j) (Heap.erase d u n m j x) := by
  let e := transpose d
  let t := change e n j false (m.log2+1) 0 m x.cols
  have q : Edit e n j false 0 m x.cols t :=
    p.vert.edit M.transpose (Apart.self _ _ _) (Nat.zero_le _) c (Nat.le_refl _) (deep m) false
  have outside k (z : t.rows k) : k ≠ j ∧ x.cols.rows k := by
    rcases (q.2 k).mp z with ⟨_,f⟩|r
    · contradiction
    · exact r
  refine ⟨p.horiz,q.1,?_,p.row,?_⟩
  · refine Ready.patch p.cache (Built.offset p.vert u) (Built.offset q.1 u)
      (fun k _ => Built.fits_pick p.horiz k) (fun k _ => Built.fits_pick p.horiz k)
      ?_ (change_local e n false (Nat.zero_le _) c (deep m)) (deep m)
    intro k v
    exact (ite_eq_right (by have := (outside k v).1;omega)).symm
  · intro k
    change t.rows k ↔ _
    rw [q.2,p.col,removed]
    simp

theorem Correct.sound (p : Correct d u n m A B x) {z : Cell} (q : x.top = some z) :
    A z.1 ∧ B z.2 := by
  obtain ⟨a,b⟩ := p.cache.correct.sound z q
  exact ⟨(p.row _).mp (picked_live b),(p.col _).mp a⟩

theorem Correct.least (p : Correct d u n m A B x) (r : A i) (s : B j) :
    ∃ z, x.top = some z ∧ value (add d u) z ≤ add d u i j := by
  have c := (p.col _).mpr s
  have a := (p.row _).mpr r
  obtain ⟨k,t,h⟩ := (p.horiz.sound j (p.vert.range _ c).2).get a
  obtain ⟨z,out,w⟩ := p.cache.correct.least (k,j) ⟨c,t⟩
  exact ⟨_,out,Int.le_trans w (h.2 _ a).le⟩

end Heap
end Planar.QMinimum
