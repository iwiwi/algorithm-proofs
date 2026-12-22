module

public import RangeMode.DeepLevel

@[expose] public section

namespace RangeMode.Deep
open Probe Packed Thin Digits

structure Sim where
  l : Nat
  G : Nat
  t : Nat
  A : Nat
  ht : 0 < t
  hl : addrBits t ≤ l
  hg : G ≤ 2^l

namespace Sim

def D (p : Sim) := p.A*p.t
def H (p : Sim) := 2^(2*p.t)
def Fits (p : Sim) (X : Book) := ∀ i < p.G, Bounded p.D p.t (X i)

structure Width (p : Sim) (w : Nat) : Prop where
  lo : 0 < w
  hi : w ≤ p.t
  tiles : w*(p.t/w) = p.t

def tag (p : Sim) (w z : Nat) (x : Vec) : Vec :=
  fun i => if w = p.t then x i else hash p.t w z (x i)

def piece (p : Sim) (w z r : Nat) (X : Book) : Book :=
  fun i => segment p.t r (p.tag w z (X i))

theorem piece_bound {p : Sim} {w i r : Nat} {X : Book} (hw : p.Width w)
    (hx : p.Fits X) (hi : i < p.G) (hr : r < p.A) (z : Nat) :
    Bounded p.t w (p.piece w z r X i) := by
  intro a ha
  unfold piece segment tag
  split
  · rename_i h; rw [h]
    exact hx i hi _ (pair_lt hr ha)
  · exact hash_bound hw.hi _ _

def recSize (p : Sim) (w : Nat) := leftSize p.t w + rightSize w
def seedArea (p : Sim) := p.G*p.G
def stepSize (p : Sim) (w : Nat) :=
  p.seedArea + p.H*(p.A*(2^p.t*(p.G*p.recSize w)))

def seedAt (p : Sim) (w : Nat) (X Y : Book) (i j : Nat) :=
  seed p.t w p.D (X i) (Y j)

def stepImage (p : Sim) (w : Nat) (X Y : Book) : Mem :=
  append p.seedArea (fun q => p.seedAt w X Y (q/p.G) (q%p.G))
    (pack (p.A*(2^p.t*(p.G*p.recSize w))) fun z =>
      pack (2^p.t*(p.G*p.recSize w)) fun r =>
        pack (p.G*p.recSize w) fun s =>
          pack (p.recSize w) fun i =>
            let x := p.piece w z r X i
            let ys := p.piece w z r Y
            append (leftSize p.t w) (levelLeft p.l p.G p.t w s x ys)
              (levelRight p.G p.t w s ys i))

def stepSeed (p : Sim) (m : Mem) (i j : Nat) := (m (pair p.G i j)).toNat

def recordAt (p : Sim) (w : Nat) (m : Mem) (z r s i : Nat) : Mem :=
  let a := p.G*p.recSize w
  let b := 2^p.t*a
  let c := p.A*b
  view (view (view (view (view m p.seedArea) (z*c)) (r*b)) (s*a)) (i*p.recSize w)

def doStep (p : Sim) (w : Nat) (m : Mem) (i j r s : Nat) : Work Nat :=
  let row := p.recordAt w m (p.stepSeed m i j) r s
  checkLevel p.l p.t w (row i) (view (row j) (leftSize p.t w))

theorem doStep_spec {p : Sim} {w i j r s : Nat} {X Y : Book} {m : Mem}
    (hw : p.Width w) (hx : p.Fits X) (hy : p.Fits Y)
    (hm : Agrees (p.stepSize w) m (p.stepImage w X Y))
    (hi : i < p.G) (hj : j < p.G) (hr : r < p.A) (hs : s < 2^p.t) :
    let z := p.seedAt w X Y i j
    let a := p.piece w z r X i
    let b := p.piece w z r Y j
    let u := p.doStep w m i j r s
    u.val = prune p.t s a b ∧
    u.time*p.t ≤ 256*p.t+(64*w*w)*dist p.t s a b := by
  have he : p.stepSeed m i j = p.seedAt w X Y i j := by
    rw [stepSeed,left_part hm _ (pair_lt hi hj)]
    simp only [pair_fst hj,pair_snd hj,Int.toNat_natCast]
  have hz : p.seedAt w X Y i j < p.H := seed_bound _ _ _ _ _
  have hv := pack_at (pack_at (pack_at (right_part hm) hz) hr) hs
  intro z a b u
  dsimp only [u,doStep]
  rw [he]
  exact level_spec p.hl p.hg hw.lo hw.tiles hj (piece_bound hw hx hi hr z)
    (piece_bound hw hy hj hr z) s (left_part (pack_at hv hi)) (right_part (pack_at hv hj))

end Sim

end RangeMode.Deep
