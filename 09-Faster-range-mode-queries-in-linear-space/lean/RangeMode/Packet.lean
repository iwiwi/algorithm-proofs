module

public import RangeMode.Stage

@[expose] public section

/-! One packet. The digit belonging to a requested row is zeroed.
The parity for its former value includes the desired output and a
sum of contributions that can all be computed inside the zero slice.
The parity for former value zero is included for uniformity. -/
namespace RangeMode.Packet
open Tensor Thin Digits Rule

theorem ins_del {r : Nat} (hr : 0 < r) (u a : Nat) :
    ins r u (del r u a) (get r u a) = a := by
  have hp : 0 < r^u := Nat.pow_pos hr
  have hl : a % r^u < r^u := Nat.mod_lt a hp
  simp only [ins,del,Digits.get,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hl,
    Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt hl,Nat.zero_add,Nat.mod_add_div]

def put (r u a h : Nat) := ins r u (del r u a) h

theorem put_own {r : Nat} (hr : 0 < r) (u a : Nat) :
    put r u a (get r u a) = a := ins_del hr u a

theorem get_put {h r : Nat} (hh : h < r) (u a : Nat) :
    get r u (put r u a h) = h := get_ins hh u _

theorem get_keep {h r i u : Nat} (hh : h < r) (hne : i ≠ u) (a : Nat) :
    get r i (put r u a h) = get r i a := by
  have hr := Nat.zero_lt_of_lt hh
  have he := get_other hh (Nat.mod_lt (a / r^u) hr) hne (del r u a)
  rw [show a / r^u % r = get r u a from rfl, ins_del hr] at he
  exact he

theorem put_lt {h r m u a : Nat} (hh : h < r) (hu : u ≤ m) (ha : a < r^(m+1)) :
    put r u a h < r^(m+1) :=
  ins_lt hh hu (del_lt (Nat.zero_lt_of_lt hh) hu ha)

theorem restore {r : Nat} (hr : 0 < r) (u a : Nat) :
    put r u (put r u a 0) (get r u a) = a := by
  unfold put
  rw [del_ins hr,ins_del hr]

/-- M = m+1 rows of length p. Every row may be any fixed
    integer linear form on these inputs. -/
structure Base where
  m : Nat
  p : Nat
  r : Nat
  E : Nat → VectorI → Int
  hp : 0 < p
  hr : 0 < r
  hE : ∀ u ≤ m, IsForm p (E u)

namespace Base

def Z (b : Base) := b.r^(b.m+1)
def W (b : Base) := b.r^b.m
def raw (b : Base) := b.p * b.Z
def coded (b : Base) := b.r * b.Z
def slice (b : Base) := b.p * b.W

theorem Z_pos (b : Base) : 0 < b.Z := Nat.pow_pos b.hr
theorem W_pos (b : Base) : 0 < b.W := Nat.pow_pos b.hr
theorem raw_pos (b : Base) : 0 < b.raw := Nat.mul_pos b.hp b.Z_pos
theorem slice_pos (b : Base) : 0 < b.slice := Nat.mul_pos b.hp b.W_pos
theorem coded_pos (b : Base) : 0 < b.coded := Nat.mul_pos b.hr b.Z_pos

theorem slice_size (b : Base) : b.slice * b.r = b.raw := by
  rw [slice,raw,W,Z,Nat.pow_succ,Nat.mul_assoc]

def atLane (b : Base) (u : Nat) (x : VectorI) (a : Nat) :=
  b.E u (fun j => x (pair b.Z j a))

def target (b : Base) (u : Nat) : Axis := ⟨b.raw,b.Z,b.atLane u⟩

theorem lane_form {b : Base} {u a : Nat} (hu : u ≤ b.m) (ha : a < b.Z) :
    IsForm b.raw (fun x => b.atLane u x a) :=
  linear_pre (b.hE u hu) (fun _ hj => coord (pair_lt hj ha))

theorem target_ok {b : Base} {u : Nat} (hu : u ≤ b.m) : OK (b.target u) :=
  ⟨b.raw_pos,b.Z_pos,fun _ ha => lane_form hu ha⟩

def addend (b : Base) (t h v : Nat) (x : VectorI) :=
  if get b.r v t = 0 then b.atLane v x (put b.r v t h) else 0

def parity (b : Base) : Axis :=
  ⟨b.raw,b.coded,fun x i =>
    sumI (b.m+1) fun v => b.addend (i % b.Z) (i / b.Z) v x⟩

theorem addend_form {b : Base} {h t v : Nat} (hh : h < b.r) (ht : t < b.Z)
    (hv : v ≤ b.m) : IsForm b.raw (b.addend t h v) := by
  unfold addend
  by_cases he : get b.r v t = 0
  · simp only [he,ite_true]
    exact lane_form hv (put_lt hh hv ht)
  · simp only [he,ite_false]
    exact linear_const _

theorem parity_ok (b : Base) : OK b.parity := by
  refine ⟨b.raw_pos,b.coded_pos,fun i hi => ?_⟩
  have hh : i / b.Z < b.r := (Nat.div_lt_iff_lt_mul b.Z_pos).mpr hi
  exact linear_total (fun _ hv => addend_form hh (Nat.mod_lt i b.Z_pos) (Nat.le_of_lt_succ hv))

def rowAddr (b : Base) (u i : Nat) :=
  pair b.Z (i / b.W) (ins b.r u (i % b.W) 0)

def codeAddr (b : Base) (u a : Nat) := pair b.Z (get b.r u a) (put b.r u a 0)

theorem row_safe {b : Base} {u i : Nat} (hu : u ≤ b.m) (hi : i < b.slice) :
    b.rowAddr u i < b.raw :=
  pair_lt ((Nat.div_lt_iff_lt_mul b.W_pos).mpr hi)
    (ins_lt b.hr hu (Nat.mod_lt i b.W_pos))

theorem code_safe {b : Base} {u a : Nat} (hu : u ≤ b.m) (ha : a < b.Z) :
    b.codeAddr u a < b.coded :=
  pair_lt (Nat.mod_lt _ b.hr) (put_lt b.hr hu ha)

def inflate (b : Base) (u : Nat) (x : VectorI) (i : Nat) :=
  x (pair b.W (i / b.Z) (del b.r u (i % b.Z)))

theorem inflate_form {b : Base} {u i : Nat} (hu : u ≤ b.m) (hi : i < b.raw) :
    IsForm b.slice (fun x => b.inflate u x i) :=
  coord (pair_lt ((Nat.div_lt_iff_lt_mul b.Z_pos).mpr hi)
    (del_lt b.hr hu (Nat.mod_lt i b.Z_pos)))

theorem slice_read {b : Base} {u a : Nat} (hu : u ≤ b.m) (ha : a < b.Z)
    (hzero : get b.r u a = 0) (x : VectorI) (j : Nat) :
    b.inflate u (fun i => x (b.rowAddr u i)) (pair b.Z j a) = x (pair b.Z j a) := by
  have hd : del b.r u a < b.W := del_lt b.hr hu ha
  have he := ins_del b.hr u a
  rw [hzero] at he
  simp only [inflate,rowAddr,pair_fst ha,pair_snd ha,pair_fst hd,pair_snd hd,he]

theorem noninterference {b : Base} {u v a h : Nat} (hu : u ≤ b.m) (hv : v ≤ b.m)
    (hne : v ≠ u) (ha : a < b.Z) (hh : h < b.r) (x : VectorI) :
    let t := put b.r u a 0
    b.addend t h v x =
      b.addend t h v (b.inflate u (fun i => x (b.rowAddr u i))) := by
  intro t
  have ht := put_lt b.hr hu ha
  have hz : get b.r u (put b.r v t h) = 0 :=
    (get_keep hh (Ne.symm hne) t).trans (get_put b.hr _ _)
  unfold addend
  split
  · unfold atLane
    apply congrArg (b.E v)
    exact funext fun j => (slice_read hu (put_lt hh hv ht) hz x j).symm
  · rfl

def repair (b : Base) (u : Nat) : Axis :=
  ⟨b.slice,b.Z,fun x a => 0 - sumI (b.m+1) (fun v =>
    if v = u then 0 else
      b.addend (put b.r u a 0) (get b.r u a) v (b.inflate u x))⟩

theorem repair_ok {b : Base} {u : Nat} (hu : u ≤ b.m) : OK (b.repair u) := by
  refine ⟨b.slice_pos,b.Z_pos,fun a ha => ?_⟩
  apply linear_sub (linear_const _)
  apply linear_total
  intro v hv
  by_cases h : v = u
  · simp only [h,ite_true]; exact linear_const _
  · simp only [h,ite_false]
    exact linear_pre (addend_form (Nat.mod_lt _ b.hr) (put_lt b.hr hu ha) (by omega))
      (fun _ hi => inflate_form hu hi)

def direct (b : Base) (u : Nat) : Axis :=
  ⟨b.raw,b.Z,fun x => fun a => b.repair u |>.op (fun i => x (b.rowAddr u i)) a⟩

def codedRow (b : Base) (u : Nat) : Axis :=
  ⟨b.raw,b.Z,fun x a => b.parity.op x (b.codeAddr u a)⟩

theorem direct_ok {b : Base} {u : Nat} (hu : u ≤ b.m) : OK (b.direct u) :=
  ⟨b.raw_pos,b.Z_pos,fun _ ha =>
    linear_pre ((repair_ok hu).2.2 _ ha) (fun _ hi => coord (row_safe hu hi))⟩

theorem codedRow_ok {b : Base} {u : Nat} (hu : u ≤ b.m) : OK (b.codedRow u) :=
  ⟨b.raw_pos,b.Z_pos,fun _ ha => b.parity_ok.2.2 _ (code_safe hu ha)⟩

theorem repair_identity {b : Base} {u a : Nat} (hu : u ≤ b.m) (ha : a < b.Z) (x : VectorI) :
    (b.direct u).op x a + (b.codedRow u).op x a = (b.target u).op x a := by
  let h := get b.r u a
  let t := put b.r u a 0
  let y := b.inflate u (fun i => x (b.rowAddr u i))
  have hh : h < b.r := Nat.mod_lt _ b.hr
  have ht : t < b.Z := put_lt b.hr hu ha
  have e := replace_term (k := b.m+1) (h := u)
    (f := fun v => b.addend t h v x)
    (g := fun v => if v = u then 0 else b.addend t h v y)
    (by omega) (by
      intro v hv he
      rw [ite_eq_right he]
      exact noninterference hu (by omega) he ha hh x)
  have eq : b.addend t h u x = b.atLane u x a := by
    rw [addend,ite_eq_left (get_put b.hr u a),restore b.hr]
  simp only [eq,ite_true] at e
  change (0 - sumI (b.m+1) (fun v => if v = u then 0 else b.addend t h v y)) +
    b.parity.op x (pair b.Z h t) = b.atLane u x a
  simp only [parity,pair_fst ht,pair_snd ht]
  omega

end Base
end RangeMode.Packet
