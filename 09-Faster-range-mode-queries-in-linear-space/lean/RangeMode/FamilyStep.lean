module

public import RangeMode.DeepDebt

@[expose] public section

namespace RangeMode.Family
open Probe Packed Thin Digits Deep

/-- A logical comparison uses A pieces chosen from C stored pieces.
Their order may be different for every query. -/
def pool (p : Sim) (C : Nat) : Sim := { p with A := C }

structure Covers (p : Sim) (C : Nat) (pick : Vec) (X Y : Book) : Prop where
  small : ∀ r < p.A, pick r < C
  equal : ∀ i < p.G, ∀ r < p.A, ∀ a < p.t,
    Y i (pair p.t (pick r) a) = X i (pair p.t r a)

theorem tag_eq {p : Sim} {C : Nat} {pick : Vec} {X X' : Book}
    (h : Covers p C pick X X') {i r : Nat} (hi : i < p.G) (hr : r < p.A)
    (w z : Nat) {a : Nat} (ha : a < p.t) :
    (pool p C).piece w z (pick r) X' i a = p.piece w z r X i a := by
  dsimp only [pool,Sim.piece,segment,Sim.tag]
  rw [h.equal i hi r hr a ha]

def test (p : Sim) (C w : Nat) (m : Mem) (i j z u s : Nat) : Work Nat :=
  let row := (pool p C).recordAt w m z u s
  checkLevel p.l p.t w (row i) (view (row j) (leftSize p.t w))

theorem test_ok {p : Sim} {C w i j r s : Nat} {X Y X' Y' : Book} {pick : Vec} {m : Mem}
    (hw : p.Width w) (hx : (pool p C).Fits X') (hy : (pool p C).Fits Y')
    (hx' : Covers p C pick X X') (hy' : Covers p C pick Y Y')
    (hm : Agrees ((pool p C).stepSize w) m ((pool p C).stepImage w X' Y'))
    (hi : i < p.G) (hj : j < p.G) (hr : r < p.A) (hs : s < 2^p.t) :
    let z := p.seedAt w X Y i j
    let a := p.piece w z r X i
    let b := p.piece w z r Y j
    let u := test p C w m i j z (pick r) s
    u.val = prune p.t s a b ∧
      u.time*p.t ≤ 256*p.t+(64*w*w)*dist p.t s a b := by
  intro z a b u
  have hz : z < (pool p C).H := seed_bound _ _ _ _ _
  have hv := pack_at (pack_at (pack_at (right_part hm) hz) (hx'.small _ hr)) hs
  have ht' : (pool p C).Width w := ⟨hw.lo,hw.hi,hw.tiles⟩
  have hh := level_spec p.hl p.hg hw.lo hw.tiles hj
    (Sim.piece_bound (p := pool p C) ht' hx hi (hx'.small _ hr) z)
    (Sim.piece_bound (p := pool p C) ht' hy hj (hy'.small _ hr) z)
    s (left_part (pack_at hv hi)) (right_part (pack_at hv hj))
  have ht : prune p.t s ((pool p C).piece w z (pick r) X' i)
      ((pool p C).piece w z (pick r) Y' j) = prune p.t s a b := by
    apply maskWord_congr; intro k hk
    rw [tag_eq hx' hi hr _ _ hk, tag_eq hy' hj hr _ _ hk]
  have hd : dist p.t s ((pool p C).piece w z (pick r) X' i)
      ((pool p C).piece w z (pick r) Y' j) = dist p.t s a b := by
    apply total_congr; intro k hk
    dsimp +instances only [neqMask,fill]
    rw [tag_eq hx' hi hr _ _ hk, tag_eq hy' hj hr _ _ hk]
  exact ⟨hh.1.trans ht,Nat.le_trans hh.2 (Nat.le_of_eq (by rw [hd]))⟩

end RangeMode.Family
