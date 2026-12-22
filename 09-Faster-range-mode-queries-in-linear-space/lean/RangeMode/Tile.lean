module

public import RangeMode.Packets

@[expose] public section

/-! Iterated rectangular tiles and grouping consecutive low digits.
An input to the product is always indexed outer coordinate first. -/
namespace RangeMode.Bulk
open Tensor Thin Digits

def Mix (a : Int) (X Y : Matrix) : Matrix := fun i j => a * X i j + Y i j
def Same (R D : Nat) (X Y : Matrix) : Prop := ∀ i < R, Agrees D (X i) (Y i)

structure Linear (R D : Nat) (f : Matrix → Int) : Prop where
  ext : ∀ X Y, Same R D X Y → f X = f Y
  add : ∀ a X Y, f (Mix a X Y) = a * f X + f Y

structure Tile where
  R : Nat
  D : Nat
  M : Nat
  f : Nat → Matrix → Int
  hr : 0 < R
  hd : 0 < D
  hm : 0 < M
  linear : ∀ u < M, Linear R D (f u)

def window (X : Matrix) (R D i z : Nat) : Matrix :=
  fun a b => X (pair R i a) (pair D z b)

theorem pair_cascade (r s i j a : Nat) :
    pair (s*r) i (pair r j a) = pair r (pair s i j) a := by
  unfold pair; grind

namespace Tile

def step (t : Tile) (u : Nat) (X : Matrix) : Matrix :=
  fun i z => t.f u (window X t.R t.D i z)

def chain (t : Tile) : Nat → Nat → Matrix → Matrix
  | 0, _, X => X
  | k+1, path, X => t.chain k (path/t.M) (t.step (path%t.M) X)

theorem step_add (t : Tile) {u : Nat} (hu : u < t.M) (a : Int) (X Y : Matrix) :
    t.step u (Mix a X Y) = Mix a (t.step u X) (t.step u Y) := by
  funext i z
  exact (t.linear u hu).add a (window X t.R t.D i z) (window Y t.R t.D i z)

theorem step_ext (t : Tile) {u R D : Nat} (hu : u < t.M) {X Y : Matrix}
    (he : Same (R*t.R) (D*t.D) X Y) : Same R D (t.step u X) (t.step u Y) := by
  intro i hi z hz
  exact (t.linear u hu).ext _ _ (fun _ ha _ hb => he _ (pair_lt hi ha) _ (pair_lt hz hb))

theorem chain_add (t : Tile) (k path : Nat) (a : Int) (X Y : Matrix) :
    t.chain k path (Mix a X Y) = Mix a (t.chain k path X) (t.chain k path Y) := by
  induction k generalizing path X Y with
  | zero => rfl
  | succ k ih => rw [chain,t.step_add (Nat.mod_lt _ t.hm),ih,chain,chain]

theorem chain_ext (t : Tile) {k R D : Nat} (path : Nat) {X Y : Matrix}
    (he : Same (R*t.R^k) (D*t.D^k) X Y) :
    Same R D (t.chain k path X) (t.chain k path Y) := by
  induction k generalizing path X Y with
  | zero => simpa only [chain,Nat.pow_zero,Nat.mul_one] using he
  | succ k ih =>
    rw [Nat.pow_succ,Nat.pow_succ t.D,← Nat.mul_assoc,← Nat.mul_assoc] at he
    exact ih _ (t.step_ext (Nat.mod_lt path t.hm) he)

theorem step_window (t : Tile) (u r d i z : Nat) (X : Matrix) :
    t.step u (window X (r*t.R) (d*t.D) i z) =
      window (t.step u X) r d i z := by
  funext a b
  unfold step window
  simp only [pair_cascade]

theorem chain_window (t : Tile) (k path i z : Nat) (X : Matrix) :
    t.chain k path (window X (t.R^k) (t.D^k) i z) 0 0 = t.chain k path X i z := by
  induction k generalizing path X with
  | zero => simp [chain,window,pair]
  | succ k ih =>
    rw [chain,Nat.pow_succ,Nat.pow_succ t.D,step_window,ih,chain]

def grouped (t : Tile) (h : Nat) : Tile where
  R := t.R^h
  D := t.D^h
  M := t.M^h
  f := fun u X => t.chain h u X 0 0
  hr := Nat.pow_pos t.hr
  hd := Nat.pow_pos t.hd
  hm := Nat.pow_pos t.hm
  linear := by
    intro u _
    constructor
    · intro X Y he
      exact t.chain_ext (R := 1) (D := 1) (k := h) u (X := X) (Y := Y)
        (by simpa using he) 0 (by decide) 0 (by decide)
    · intro a X Y
      rw [chain_add]; rfl

theorem grouped_step (t : Tile) (h u : Nat) (X : Matrix) :
    (t.grouped h).step u X = t.chain h u X :=
  funext fun i => funext fun z => t.chain_window h u i z X

theorem chain_low (t : Tile) (k path : Nat) (X : Matrix) :
    t.chain k (path % t.M^k) X = t.chain k path X := by
  induction k generalizing path X with
  | zero => rfl
  | succ k ih =>
    rw [chain,chain,Nat.pow_succ',Nat.mod_mul_right_div_self,
      Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right _ _),ih]

theorem split_chain (t : Tile) (h k path : Nat) (X : Matrix) :
    t.chain (h+k) path X = t.chain k (path/t.M^h) (t.chain h path X) := by
  induction h generalizing path X with
  | zero => simp [chain]
  | succ h ih =>
    rw [Nat.succ_add,chain,ih,chain,Nat.pow_succ',Nat.div_div_eq_div_mul]

theorem grouped_chain (t : Tile) (h k path : Nat) (X : Matrix) :
    (t.grouped h).chain k path X = t.chain (h*k) path X := by
  induction k generalizing path X with
  | zero => simp [chain]
  | succ k ih =>
    rw [chain,t.grouped_step,ih,Nat.mul_succ,Nat.add_comm,t.split_chain h]
    change t.chain (h*k) (path / t.M^h) (t.chain h (path%t.M^h) X) = _
    rw [chain_low]

def E (t : Tile) (u : Nat) (x : VectorI) := t.f u (fun a b => x (pair t.D a b))

theorem E_form (t : Tile) (u : Nat) (hu : u < t.M) : IsForm (t.R*t.D) (t.E u) := by
  constructor
  · intro x y he
    exact (t.linear u hu).ext _ _ (fun _ hi _ hj => he _ (pair_lt hi hj))
  · intro a x y
    exact (t.linear u hu).add a (fun i j => x (pair t.D i j)) (fun i j => y (pair t.D i j))

def base (t : Tile) (r : Nat) (hr : 0 < r) : Packet.Base where
  m := t.M-1
  p := t.R*t.D
  r := r
  E := t.E
  hp := Nat.mul_pos t.hr t.hd
  hr := hr
  hE := fun u hu => t.E_form u (by have := t.hm; omega)

theorem base_Z (t : Tile) {r : Nat} (hr : 0 < r) :
    (t.base r hr).Z = r^t.M := by
  change r^(t.M-1+1) = _
  rw [Nat.sub_add_cancel t.hm]

end Tile
end RangeMode.Bulk
