module

public import Diameter.PadMetric

@[expose] public section

/-!
# Padding a numbered loopless spherical map

The size and construction costs depend on the input incidence
count. The padded map may have parallel edges.
-/

namespace Diameter

open Planar.QCircuit CycleRanks

structure Padded {V D : Type} (A : Layout V D) (w : D → Int) (W : Nat) where
  X : Type
  Y : Type
  F : Type
  G : Layout X Y
  face : Y → F
  d : Y
  n : Nat
  h : Nat
  f : Nat
  S : G.Sphere face n h f
  ok : G.Loopless
  tri : G.Tri
  o : Origin G
  height : X → Nat
  marked : Graded o W height
  exact : o.Exact
  lift : V → o.Point
  back : o.Point → V
  keep : Preserves A w o lift back

namespace Padded

open Padding Boundary

variable {V D F : Type} {A : Layout V D} {face : D → F} {w : D → Int} {W : Nat}
  {h n f k : Nat} (S : A.Sphere face n h f) (ok : A.Loopless) (d : D)
  (lo : ∀ d, 0 ≤ w d) (hi : ∀ d, w d ≤ (W : Int))

theorem legal (t : Padded A w W) : Start.Legal t.G :=
  ⟨⟨_,_,_,_,_,⟨t.S⟩⟩,t.ok,t.tri⟩

def wrap (S : A.Sphere face n h f) (ok : A.Loopless) (d : D)
    (lo : ∀ d, 0 ≤ w d) (hi : ∀ d, w d ≤ (W : Int))
    (C : Chart A.next face h) (r : Enumeration (Ring C.len))
    (pre : Place C → Place C) (q : (bands C pre).Sound A) : Padded A w W :=
  let t := q.join S.toValid ok
  ⟨Vertex C,Inc C,_,t.map,Prod.fst,native C d,_,_,_,
    q.sphere S ok d r.ix S.faces,t.loopless,t.triangle,
    origin C pre q S.toValid ok W w lo,ht C,graded C pre q S.toValid ok W w lo hi,
    faithful C pre q S.toValid ok W w lo hi,_,_,preserves C pre q S.toValid ok W w lo⟩

def space (h f k : Nat) := h+Record.grid h k+f ≤ 2^k

def make (S : A.Sphere face n h f) (ok : A.Loopless) (d : D)
    (lo : ∀ d, 0 ≤ w d) (hi : ∀ d, w d ≤ (W : Int))
    (room : space h f k) : Meter (Padded A w W) :=
  letI := Enumeration.equal S.darts
  letI : Inhabited D := ⟨d⟩
  have z : h+Record.grid h k+f ≤ 2^k := room
  have cap : h ≤ 2^k := by omega
  have fit : Record.grid h k ≤ 2^k := by omega
  let a := CycleRanks.build S.darts S.faces S.regions d cap (by omega)
  let r := Record.build a.out S.darts cap fit
  let b := equip a.out S.darts r.out.ix d
  have g : r.out.n ≤ Record.grid h k := Record.bound ..
  have q : b.out.Sound A := (equip_spec a.out S.toValid ok S.darts r.out.ix d
    (k:=k) (by omega)).1
  ⟨wrap S ok d lo hi a.out r.out b.out.prev q,a.work+r.work+b.work+30⟩

def fee (h f k : Nat) :=
  let g := Record.grid h k
  CycleRanks.fee h f k+(Enumeration.fee g k + 5 + 30*g)+
    (Enumeration.fee (h+g) k + 30*(h+g) + 7)+30

theorem mono {a b k : Nat} (e : a ≤ b) : Enumeration.fee a k ≤ Enumeration.fee b k :=
  Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_right _ e) _) (Nat.mul_le_mul_left _ e)

theorem spec (room : space h f k) :
    let z := make S ok d lo hi room
    z.out.n ≤ n+Record.grid h k+f ∧
    z.out.h ≤ (h+Record.grid h k+Record.grid h k)*3 ∧
    z.out.f ≤ h+Record.grid h k+Record.grid h k ∧
    z.work ≤ fee h f k := by
  letI := Enumeration.equal S.darts
  letI : Inhabited D := ⟨d⟩
  have z : h+Record.grid h k+f ≤ 2^k := room
  have cap : h ≤ 2^k := by omega
  have fit : Record.grid h k ≤ 2^k := by omega
  let a := CycleRanks.build S.darts S.faces S.regions d cap (by omega)
  let r := Record.build a.out S.darts cap fit
  have g : r.out.n ≤ Record.grid h k := Record.bound ..
  have p := (equip_spec a.out S.toValid ok S.darts r.out.ix d
    (k:=k) (by omega)).2
  have u := Nat.add_le_add_left g h
  have l := Nat.add_le_add u g
  refine ⟨show n+(r.out.n+f) ≤ _ by omega,Nat.mul_le_mul_right 3 l,l,?_⟩
  exact Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add (CycleRanks.cost S.darts S.faces S.regions d cap (by omega))
      (Record.bill a.out S.darts cap fit)) (Nat.le_trans p
        (Nat.add_le_add_right (Nat.add_le_add (mono u) (Nat.mul_le_mul_left _ u)) _))) _

open Growth

theorem linear {H : Nat} (pos : 0 < H) (x : h ≤ H) (y : f ≤ H) :
    fee h f k ≤ base k ^ 32 * H := by
  simp only [fee,Record.grid,CycleRanks.fee,Enumeration.fee,Buckets.fee,Injection.fee]
  apply Growth.expand
  · linear_count
  decide

end Padded
end Diameter
