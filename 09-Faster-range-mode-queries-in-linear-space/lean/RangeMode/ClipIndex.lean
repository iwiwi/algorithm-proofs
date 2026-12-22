module

public import RangeMode.ClipSizes

@[expose] public section

namespace RangeMode.Clip
open Probe Packed Thin Digits Deep Fringe Ladder Meet

/-- All choices of the two exponents and of the multiplication seed
for one long list in a section. -/
structure Index extends Meet.Atlas where
  d : Nat
  hd : d ≤ toAtlas.r

namespace Index

def tile (z : Index) (e u : Nat) : Tile := ⟨z.index e,u,z.d,z.hd⟩
def tileAt (z : Index) (l r f : Items) :=
  z.tile (max (z.e l.n) (z.e r.n)) (z.e f.n)
def tileF (z : Index) (f : Items) := z.tile 0 (z.e f.n)
def rad (z : Index) := 5*z.r+1
def entry (z : Index) := z.Z^18
def family (z : Index) := z.seeds*z.entry
def line (z : Index) := z.rad*z.family
def aux (z : Index) := z.rad*z.line
def store (z : Index) := z.words+(Jump.cells z.t+z.aux)

def fill (z : Index) (l : Items) : Mem :=
  append z.words (z.write l) (append (Jump.cells z.t) (Jump.table z.t)
    (pack z.line fun e => pack z.family fun u => pack z.entry fun s =>
      ((z.tile e u).map l s).table))

def lookup (z : Index) (a : Mem) (e u s : Nat) :=
  let m := view (view a z.words) (Jump.cells z.t)
  view (view (view m (e*z.line)) (u*z.family)) (s*z.entry)

def compact (z : Index) (f : Items) (s : Nat) : Mem :=
  let p := z.tileF f
  append 1 (fun _ => z.e f.n) (p.box.writeList (p.mask f s))
def short (z : Index) (f : Items) (s : Nat) :=
  let p := z.tileF f
  1+p.box.listWords (p.mask f s)

def point (z : Index) (a b v : Mem) (s : Nat) (e u : Nat) (g : Vec) :=
  (z.tile e u).query (z.atSeed a e s) (z.atSeed b e s)
    (z.lookup a e u s) (view v 1) (view a z.words) g
def run (z : Index) (a b v : Mem) (s : Nat) (g : Vec) :=
  Work.charge 256 (z.point a b v s (Atlas.selectE a b) (v 0).toNat g)

theorem store_le (z : Index) : z.store ≤ z.Z^27 := by
  have ht : z.t < z.Z := Nat.lt_two_pow_self
  have hu : 8*z.r ≤ z.t := (z.index 0).tall
  have hr : z.rad ≤ z.Z := by unfold rad; omega
  have hx : z.aux ≤ z.Z^26 := by
    apply Nat.le_trans (Nat.mul_le_mul hr (Nat.mul_le_mul_right z.family hr))
    unfold family entry Atlas.seeds
    rw [← Nat.pow_add,← Nat.pow_succ',← Nat.pow_succ']; exact Nat.le_refl _
  have he : z.Z^25 ≤ z.Z^26 := (z.index 0).bigger (by decide)
  have hn : z.words ≤ z.Z^26 := Nat.le_trans z.words_le he
  have hc : Jump.cells z.t ≤ z.Z^26 :=
    Nat.le_trans (z.tile 0 0).cells ((z.index 0).bigger (by decide))
  have := Nat.mul_le_mul_left (z.Z^26) (z.index 0).wide
  change z.Z^26*32 ≤ z.Z^26*z.Z at this
  rw [store,Nat.pow_succ]; omega

theorem fits_at {z : Index} {l r f : Items}
    (hl : z.toAtlas.small l) (hr : z.toAtlas.small r) (hf : z.toAtlas.small f)
    (hh : l.trueHits f ≤ f.n) :
    (z.tileAt l r f).Fits l r f := by
  have he := Atlas.left hf hf
  rw [Atlas.shape,Nat.max_self] at he
  exact ⟨Atlas.left hl hr,Atlas.right hl hr,he,hh⟩

end Index

end RangeMode.Clip
