module

public import RangeMode.Corners
public import RangeMode.Linear
public import RangeMode.Bucket

@[expose] public section

/-! A new linear-space regime for all input arrays. The powers of two
keep all divisions in the online algorithm exact or rounded by shifts. -/
namespace RangeMode.Packed
open Probe Patch

/-- D heavy coordinates, cap F with C groups, grid step B, Q boundaries, G groups of W
boundaries. Labels for t coordinates fit in one packet. e is the
rank bucket width. H controls the field widths. -/
structure Plan where
  D : Nat
  F : Nat
  C : Nat
  B : Nat
  Q : Nat
  G : Nat
  W : Nat
  H : Nat
  t : Nat
  e : Nat
  a : Nat
  b : Nat
  f_pow : F = 2^a
  f_eq : F = C*t
  bc : B ≤ C
  b_pow : B = 2^b
  d_eq : D = B*t
  q_eq : Q = F*t
  grid : Q = G*W
  buckets : G = W^6*e
  lanes : W = t*H
  small : W < 2^H
  hp : 0 < H
  tp : 4 ≤ t
  ep : 0 < e
  head : 1024*W ≤ a
  room : 2*a+1 ≤ B

namespace Plan

def N (z : Plan) := z.F*z.F
def core (z : Plan) := z.F*z.G
def s (z : Plan) := 4*z.W
def R (z : Plan) := z.W^6
def modulus (z : Plan) := 4*z.W
def macroOf (z : Plan) (i : Nat) := i/z.W
def start (z : Plan) (i : Nat) := z.macroOf i * z.W

theorem bp (z : Plan) : 0 < z.B := z.b_pow ▸ Nat.pow_pos (by decide)
theorem fp (z : Plan) : 0 < z.F := z.f_pow ▸ Nat.pow_pos (by decide)
theorem tpos (z : Plan) : 0 < z.t := Nat.lt_of_lt_of_le (by decide) z.tp
theorem dp (z : Plan) : 0 < z.D := z.d_eq ▸ Nat.mul_pos z.bp z.tpos
theorem df (z : Plan) : z.D ≤ z.F := by
  rw [z.d_eq,z.f_eq]; exact Nat.mul_le_mul_right _ z.bc
theorem cp (z : Plan) : 0 < z.C := Nat.lt_of_lt_of_le z.bp z.bc
theorem wp (z : Plan) : 0 < z.W := z.lanes ▸ Nat.mul_pos z.tpos z.hp
theorem qp (z : Plan) : 0 < z.Q := z.q_eq ▸ Nat.mul_pos z.fp z.tpos
theorem gp (z : Plan) : 0 < z.G := Nat.pos_of_mul_pos_right (z.grid ▸ z.qp : 0 < z.G*z.W)
theorem sp (z : Plan) : 0 < z.s := Nat.mul_pos (by decide) z.wp

theorem tw (z : Plan) : z.t ≤ z.W :=
  Nat.le_trans (Nat.le_mul_of_pos_right _ z.hp) (Nat.le_of_eq z.lanes.symm)

theorem four (z : Plan) : 4*z.B ≤ z.D := by
  rw [z.d_eq,Nat.mul_comm 4]; exact Nat.mul_le_mul_left _ z.tp

theorem sq (z : Plan) : z.Q*z.C = z.N := by
  rw [z.q_eq,N,Nat.mul_assoc,Nat.mul_comm z.t,← z.f_eq]

theorem cover (z : Plan) : z.Q*z.B = z.D*z.F := by
  rw [z.q_eq,z.d_eq]; ac_rfl

theorem sq_le (z : Plan) : z.Q*z.B ≤ z.N := by
  rw [← z.sq]; exact Nat.mul_le_mul_left _ z.bc

theorem fn (z : Plan) : z.F ≤ z.N := Nat.le_mul_of_pos_right _ z.fp
theorem dn (z : Plan) : z.D ≤ z.N := Nat.le_trans z.df z.fn

theorem q2 (z : Plan) : z.Q^2 = z.N*z.t^2 := by rw [z.q_eq,Nat.mul_pow,N,Nat.pow_two z.F]

theorem qb (z : Plan) : z.Q*z.F = z.N*z.t := by rw [z.q_eq,N]; ac_rfl

theorem qw (z : Plan) : z.Q ≤ z.N := by
  rw [← z.sq]; exact Nat.le_mul_of_pos_right _ z.cp

theorem mw (z : Plan) : z.G*z.D ≤ z.N := by
  apply Nat.le_trans (Nat.mul_le_mul_left _ z.df)
  apply Nat.le_of_mul_le_mul_right _ z.wp
  rw [Nat.mul_right_comm,← z.grid,z.qb]; exact Nat.mul_le_mul_left _ z.tw

theorem fg (z : Plan) : z.F = z.G*z.H := by
  apply Nat.eq_of_mul_eq_mul_right z.tpos
  rw [← z.q_eq,z.grid,z.lanes,Nat.mul_assoc,Nat.mul_comm z.H]

theorem gf (z : Plan) : z.G ≤ z.F := by
  rw [z.fg]; exact Nat.le_mul_of_pos_right _ z.hp

theorem core_le (z : Plan) : z.core ≤ z.N := Nat.mul_le_mul_left _ z.gf

theorem core_pos (z : Plan) : 0 < z.core := Nat.mul_pos z.fp z.gp

theorem grid_core (z : Plan) : z.Q^2 = z.core*(z.t*z.W) := by
  rw [Nat.pow_two,core]
  calc
    _ = (z.F*z.t)*(z.G*z.W) := by rw [← z.q_eq,← z.grid]
    _ = _ := by ac_rfl

theorem core_payload {z : Plan} (h : z.D ≤ z.G) : z.Q*z.B ≤ z.core := by
  rw [z.cover,core,Nat.mul_comm z.D]; exact Nat.mul_le_mul_left _ h

theorem clump (z : Plan) : z.G*z.D ≤ z.Q*z.B := by
  rw [z.cover,Nat.mul_comm z.G]
  exact Nat.mul_le_mul_left _ z.gf

theorem nb (z : Plan) : z.N = 2^(2*z.a) := by
  rw [N,z.f_pow,← Nat.pow_add,Nat.two_mul]

theorem macro_lt {z : Plan} {i : Nat} (hi : i < z.Q) : z.macroOf i < z.G :=
  (Nat.div_lt_iff_lt_mul z.wp).mpr (z.grid ▸ hi)

theorem segment (z : Plan) (i : Nat) : z.start i ≤ i ∧ i < z.start i+z.W := by
  have h := Nat.mod_add_div i z.W
  have hp := Nat.mod_lt i z.wp
  rw [Nat.mul_comm z.W] at h
  unfold start macroOf; omega

theorem at_row {z : Plan} {g v : Nat} (hv : v < z.W) :
    z.macroOf (Digits.pair z.W g v) = g := Digits.pair_fst hv g

theorem npos (z : Plan) : 0 < z.N := Nat.mul_pos z.fp z.fp

theorem heavy_cost (z : Plan) : z.s ≤ z.B := by
  have h1 := z.head
  have h2 := z.room
  unfold s; omega

end Plan

theorem one_term {n i : Nat} (hi : i < n) (f : Nat → Nat) :
    f i ≤ total n f := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [total]
    by_cases he : i = n
    · subst i; omega
    · have := ih (by omega); omega

theorem count_pos {n : Nat} {P : Nat → Bool} (h : 0 < total n (fun i => bit (P i))) :
    ∃ i < n, P i = true := by
  induction n with
  | zero => exact (Nat.lt_irrefl _ h).elim
  | succ n ih =>
    rw [total] at h
    cases he : P n with
    | true => exact ⟨n,by omega,he⟩
    | false =>
      rw [he,show bit false = 0 from rfl] at h
      obtain ⟨i,hi,hp⟩ := ih (by omega)
      exact ⟨i,by omega,hp⟩

theorem count_le {n : Nat} {P R : Nat → Bool} (h : ∀ i < n, P i = true → R i = true) :
    total n (fun i => bit (P i)) ≤ total n (fun i => bit (R i)) := by
  apply total_le
  intro i hi
  cases e : P i with
  | false => exact Nat.zero_le _
  | true => rw [h i hi e]; exact Nat.le_refl _

end RangeMode.Packed
