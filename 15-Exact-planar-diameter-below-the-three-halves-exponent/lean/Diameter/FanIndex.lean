module

public import Diameter.FanFamily

@[expose] public section

/-!
# From input layers to sparse diagrams

The input for preprocessing consists only of the rotation, triangular
faces, source corners and the lengths. A query supplies one choice
and one scalar per block. The disk and distances are proof parameters.
-/

namespace Diameter.Layers

open Planar.QCircuit Polygon Trees Cycles

variable {V D F : Type} {A : Layout V D} {n h f m k r : Nat}
  {inner : V → Bool} {v : D → Int} {B : Disk V D F} {a : Trees.Faces D F}
  {scene : Nat → D → Int} {menu : Menu}

structure Space (B : Disk V D F) (r k : Nat) : Prop where
  sources : 0 < B.m
  vertices : B.n+B.m ≤ 2^k
  darts : B.h+B.m*2 < 2^k
  faces : B.f ≤ 2^k
  height : r*B.m ≤ 2^k

def ports (A : Layout V D) (J : Index D h) : Cluster.Ports D := ⟨A.rev,code J⟩

theorem Space.key (cap : Space B r k) : Climb.Keys (code B.S.vertices) k :=
  codes _ (by have := cap.vertices; omega)

theorem Space.proper (cap : Space B r k) : Cluster.Proper (ports B.A B.S.darts) k := by
  have keys := codes B.S.darts (k:=k) (by have := cap.darts; omega)
  exact ⟨B.S.dual,B.S.different,keys.one,keys.size⟩

theorem mono_fee {x y : Nat} (lt : x ≤ y) (k l f : Nat) :
    prepFee k k k k l f x ≤ prepFee k k k k l f y := by
  have vol : volume k l f x ≤ volume k l f y :=
    Nat.add_le_add_left (Trees.mono (Nat.mul_le_mul_left _ lt) k l) _
  have prep : convertCost k k l f x ≤ convertCost k k l f y :=
    Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ lt) _) _)
      (Nat.mul_le_mul_right _ vol)
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right
    (Nat.add_le_add prep (Nat.mul_le_mul_left _ lt)) _) (Nat.mul_le_mul_right _ (Trees.mono lt k l)))
    (Nat.mul_le_mul_right _ (Trees.mono vol k l))

def fee (k : Nat) := Cofacial.price k + pathCost k k k + k + 10

def cost (n h f m r k : Nat) :=
  1+(Cofacial.fee n h m k+3)*r + overhead h m r k + 5 +
    prepFee k k k k (r*m) f (r*Cofacial.limit h m k)

structure Atlas (V D F : Type) where
  dist : Data V D
  books : Books V D F

variable [DecidableEq D] [DecidableEq V] [Inhabited V] [Inhabited D]

def prepare (A : Layout V D) (I : Index V n) (J : Index D h) (scene : Nat → D → Int)
    (first : D) (sites : Fin m → D) (r k : Nat) (a : Trees.Faces D F) :
    Meter (Atlas V D F) :=
  let q := index A I J scene first sites r k
  let c := pack m r q.out
  let b := Trees.build A (code I) (ports A J) k k 0 (r*m) a c.out
  ⟨⟨q.out,b.out⟩,q.work+c.work+5+b.work⟩

def query (A : Layout V D) (I : Index V n) (a : Trees.Faces D F) (out : F) (m : Nat)
    (inner : V → Bool) (z : Atlas V D F) (menu : Menu) :=
  Trees.query A out m (code I) a z.books (version m menu) (score z.dist menu inner)

theorem spec (cap : Space B r k) (fit : Fits B a) (mix : Mix B inner v r scene menu) :
    let z := prepare B.A B.S.vertices B.S.darts scene B.L.first (Attach.select B.L) r k a
    let y := query B.A B.S.vertices a B.out B.m inner z.out menu
    z.work ≤ cost B.n B.h B.f B.m r k ∧
    (∀ i j, (i,j) ∈ y.out ↔ B.links (Disk.all B.m) i j) ∧
    y.out.length ≤ 2*B.m ∧ y.work ≤ diagramCost B.m k k k (fee k) := by
  have hm := cap.sources
  have hi := mix.width 0 hm
  have lt : 0 < r*B.m := Nat.mul_pos (by omega) hm
  have height : r*B.m-0 ≤ 2^k := cap.height
  have lim : B.n < 2^k := by have := cap.vertices; omega
  obtain ⟨ok,w⟩ := index_spec B.S B.L (scene:=scene)
    (fun j hj => (mix.layers _ hj).nonneg) hm cap.vertices cap.darts
  have fam := mix.family ok hm
  constructor
  · have build := Trees.build_spec cap.key cap.proper rfl fit fam lt height cap.faces lim
    rw [Nat.sub_zero] at build
    have charge := Nat.le_trans build (mono_fee ok.packed.1 _ _ _)
    exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add w ok.packed.2) _) charge
  exact Trees.query_spec cap.key cap.proper rfl fit fam height cap.faces lim
    (by unfold fee; omega) (by unfold fee; omega)
    (by intro j hj; unfold fee version; dsimp only; omega)
    (mix.available ok (by unfold fee; omega))

end Diameter.Layers
