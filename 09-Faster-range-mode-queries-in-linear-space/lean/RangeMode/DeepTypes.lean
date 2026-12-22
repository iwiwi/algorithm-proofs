module

public import RangeMode.DeepDebt
public import RangeMode.Witness
public import RangeMode.Euclid

@[expose] public section

namespace RangeMode.Deep
open Probe Packed Thin Digits

/-- G coarse boundaries of M fine points each. The key groups have
length E. R is the alphabet of the fine residuals. -/
structure Frame where
  p : Sim
  P : Bulk.Product
  M : Nat
  E : Nat
  R : Nat
  groups : Nat
  hm : 0 < M
  he : 0 < E
  hr : 0 < R
  hn : P.n = p.G*M
  hw : P.w = p.G*M
  hd : P.d = p.D
  split : groups*E = p.D

structure Source where
  X : Book
  alive : Nat → Mask
  v : Book

namespace Frame

def Q (b : Frame) := b.p.G*b.M
def Z (b : Frame) := 2^b.p.t
def anchor (b : Frame) (i : Nat) := i/b.M

theorem zp (b : Frame) : 0 < b.Z := Nat.pow_pos (by decide)
theorem anchor_lt {b : Frame} {i : Nat} (hi : i < b.Q) : b.anchor i < b.p.G :=
  (Nat.div_lt_iff_lt_mul b.hm).mpr hi

structure Fits (b : Frame) (u : Source) : Prop where
  coarse : ∀ a < b.p.G, Bounded b.p.D b.p.l (u.X a)
  below : ∀ i < b.Q, ∀ k < b.p.D, u.v i k < b.R

def num (b : Frame) := b.groups*b.R*b.R*b.Z
def code (b : Frame) (g a d z : Nat) := pair b.Z (pair b.R (pair b.R g a) d) z
def group (b : Frame) (r : Nat) := r/b.Z/b.R/b.R
def leftV (b : Frame) (r : Nat) := r/b.Z/b.R%b.R
def rightV (b : Frame) (r : Nat) := r/b.Z%b.R
def label (b : Frame) (r : Nat) := r%b.Z

theorem code_eq {b : Frame} {a d z : Nat} (ha : a < b.R) (hd : d < b.R)
    (hz : z < b.Z) (g r : Nat) :
    b.code g a d z = r ↔
      g = b.group r ∧ a = b.leftV r ∧ d = b.rightV r ∧ z = b.label r := by
  constructor
  · intro e
    rw [← e]
    simp [group,code,leftV,rightV,label,pair_fst hz,pair_snd hz,pair_fst hd,pair_snd hd,
      pair_fst ha,pair_snd ha]
  · rintro ⟨rfl',h1,h2,h3⟩
    rw [rfl',h1,h2,h3,code,group,leftV,rightV,label,Rule.pair_eta,Rule.pair_eta,Rule.pair_eta]

def viable (b : Frame) (u : Source) (i j k : Nat) :=
  u.alive (b.anchor i) k && u.alive (b.anchor j) k

def stamp (b : Frame) (u : Source) (i j m : Nat) : Stamp :=
  fun k => if b.viable u i j k then
    some (b.code (k/b.E) (u.v i k) (u.v j k) (u.X (b.anchor j) k%m))
  else none

theorem stamp_bound {b : Frame} {u : Source} {i j k m : Nat}
    (hf : b.Fits u) (hi : i < b.Q) (hj : j < b.Q) (hk : k < b.p.D)
    (hp : 0 < m) (hm : m < b.Z) (hv : b.viable u i j k) :
    ∃ a < b.num, b.stamp u i j m k = some a := by
  have hg : k/b.E < b.groups := (Nat.div_lt_iff_lt_mul b.he).mpr (by rwa [b.split])
  unfold stamp; rw [ite_eq_left hv]
  exact ⟨_,pair_lt (pair_lt (pair_lt hg (hf.below i hi k hk)) (hf.below j hj k hk))
    (Nat.lt_trans (Nat.mod_lt _ hp) hm),rfl⟩

theorem stamp_spec {b : Frame} {u : Source} {i j k m : Nat}
    (hf : b.Fits u) (hi : i < b.Q) (hj : j < b.Q) (hk : k < b.p.D)
    (hp : 0 < m) (hm : m < b.Z) (a : Nat) :
    b.stamp u i j m k = some a ↔
      b.viable u i j k ∧ k/b.E = b.group a ∧ u.v i k = b.leftV a ∧ u.v j k = b.rightV a ∧
        u.X (b.anchor j) k%m = b.label a := by
  unfold stamp; split
  · rename_i h
    rw [Option.some.injEq,code_eq (hf.below i hi k hk) (hf.below j hj k hk)
      (Nat.lt_trans (Nat.mod_lt _ hp) hm)]
    simp only [h,true_and]
  · rename_i h
    simp [h]

def U (b : Frame) (u : Source) (m s a : Nat) : Matrix := fun i k =>
  if u.alive (b.anchor i) k ∧ k/b.E = b.group a ∧ u.v i k = b.leftV a ∧
      (u.X (b.anchor i) k%m+s)%m = b.label a then 1 else 0

def V (b : Frame) (u : Source) (m a : Nat) : Matrix := fun j k =>
  if u.alive (b.anchor j) k ∧ u.v j k = b.rightV a ∧
      u.X (b.anchor j) k%m = b.label a then 1 else 0

def validKey (b : Frame) (u : Source) (i j m c a k : Nat) :=
  decide (b.stamp u i j m k = some a ∧ u.X (b.anchor i) k+c = u.X (b.anchor j) k)

def bill (b : Frame) (u : Source) (i j c m : Nat) :=
  debits (u.X (b.anchor i)) (u.X (b.anchor j)) c m (b.stamp u i j m) b.p.D

theorem factor_eq {b : Frame} {u : Source} {i j k m : Nat}
    (hf : b.Fits u) (hi : i < b.Q) (hj : j < b.Q) (hk : k < b.p.D)
    (hp : 0 < m) (hm : m < b.Z) (c a : Nat) :
    b.U u m (c%m) a i k * b.V u m a j k =
    ((bit (b.validKey u i j m c a k) + expense (u.X (b.anchor i))
      (u.X (b.anchor j)) c m (b.stamp u i j m) k a : Nat) : Int) := by
  have he := stamp_spec hf hi hj hk hp hm a
  simp only [viable,Bool.and_eq_true] at he
  simp only [U,V,validKey,expense,bit,spurious,Bool.and_eq_true,decide_eq_true_eq,
    ← Nat.add_mod,he]
  by_cases hx : u.X (b.anchor i) k+c = u.X (b.anchor j) k
  · rw [hx]; split <;> split <;> split <;> split <;> grind
  · split <;> split <;> split <;> split <;> grind

end Frame

end RangeMode.Deep
