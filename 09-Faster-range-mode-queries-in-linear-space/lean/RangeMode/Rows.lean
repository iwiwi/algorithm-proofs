module

public import RangeMode.Striping

@[expose] public section

/-! One compressed factor index. Output chunks are concatenated in
lane order. Query time pays for *every* chunk. -/
namespace RangeMode.Bulk
open Tensor Thin Packet Digits

structure Index where
  t : Tile
  r : Nat
  g : Nat
  k : Nat
  s : Nat
  C : Nat
  hr : 0 < r
  dim : t.R*t.D = g*r
  hc : 0 < C

namespace Index

def L (I : Index) := I.t.base I.r I.hr
def width (I : Index) := I.L.Z^I.k
def lanes (I : Index) := I.C*I.width
def unitWords (I : Index) := I.L.space I.k I.s
def rowWords (I : Index) := I.C*I.unitWords
def space (I : Index) (q : Nat) := q * I.rowWords
def input (I : Index) (q : Nat) := (q * I.t.R^I.k) * (I.lanes * I.t.D^I.k)

theorem width_pos (I : Index) : 0 < I.width := Nat.pow_pos I.L.Z_pos
theorem lanes_pos (I : Index) : 0 < I.lanes := Nat.mul_pos I.hc I.width_pos
theorem split (I : Index) : I.L.p = I.g * I.L.r := I.dim
theorem narrow (I : Index) : I.L.r ≤ I.L.p :=
  Nat.le_trans (Nat.le_mul_of_pos_left _ (Base.factor_pos I.split)) (Nat.le_of_eq I.split.symm)

theorem input_eq (I : Index) (q : Nat) : I.input q = q * (I.C * I.L.raw^I.k) := by
  have he : I.L.raw = I.t.R*I.t.D*I.L.Z := rfl
  rw [input,lanes,width,he,Nat.mul_pow,Nat.mul_pow]; ac_rfl

theorem space_bound (I : Index) (q : Nat) :
    I.space q * I.g^I.s ≤ 2^I.k * I.input q := by
  rw [space,rowWords,unitWords,Nat.mul_assoc,Nat.mul_assoc,I.input_eq]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Base.stride_bound I.split I.k I.s)))
    (Nat.le_of_eq (by ac_rfl))

def stripe (I : Index) (X : Matrix) (i b : Nat) := I.t.rawInput I.L.Z I.k X i b

def rowImage (I : Index) (X : Matrix) (i : Nat) :=
  pack I.unitWords (fun b => I.L.build I.k I.s (I.stripe X i b))

def build (I : Index) (X : Matrix) := pack I.rowWords (I.rowImage X)

theorem stripe_eq {I : Index} {X Y : Matrix} {q i b : Nat}
    (he : Same (q*I.t.R^I.k) (I.lanes*I.t.D^I.k) Y X) (hi : i < q) (hb : b < I.C) :
    Agrees (I.L.raw^I.k) (I.stripe Y i b) (I.stripe X i b) := by
  intro j hj
  have hv := I.t.physical_bounds (k := I.k) I.L.Z_pos hi hb (j := j) hj
  exact he _ hv.1 _ hv.2

/-- a includes the access time for a virtual original entry. In addition
    each physical address walks k digits using suffix strides. -/
def cost (I : Index) (a : Nat) := a + 128*(I.k+1)
def unitTime (I : Index) (a : Nat) :=
  I.L.time I.k I.s (I.cost a) + 64*(I.k+1) + 12*I.width
def time (I : Index) (a : Nat) := 64*(I.k+1) + I.C * I.unitTime a

def part (I : Index) (a path : Nat) (Y : Matrix) (row : Mem) (i b : Nat) : Work VectorI :=
  I.L.query (I.t.paths I.k path) I.s (I.cost a) (I.stripe Y i b) (view row (b*I.unitWords))

def query (I : Index) (a path : Nat) (Y : Matrix) (mem : Mem) (i : Nat) : Work VectorI :=
  let row := view mem (i*I.rowWords)
  ⟨pack I.width (fun b => (I.part a path Y row i b).val), I.time a⟩

theorem part_eq {I : Index} {X Y : Matrix} {q i b : Nat}
    (he : Same (q*I.t.R^I.k) (I.lanes*I.t.D^I.k) Y X)
    {row : Mem} (hm : Agrees I.rowWords row (I.rowImage X i)) (hi : i < q) (hb : b < I.C)
    (a path : Nat) :
    Agrees I.width (I.part a path Y row i b).val
      (fun z => I.t.chain I.k path X i (pair I.width b z)) := by
  have ht := I.t.path_labels I.hr I.k path
  have hr := stripe_eq he hi hb
  have mp : Agrees (I.L.space I.k I.s) (view row (b*I.unitWords))
      (I.L.build I.k I.s (I.stripe X i b)) := pack_at hm hb
  have e := I.t.path_len I.k path
  have eq := Base.query_eq I.split ht (s := I.s) (raw := I.stripe Y i b)
    (x := I.stripe X i b) (mem := view row (b*I.unitWords))
    (by rw [e]; exact hr) (by rw [e]; exact mp) (I.cost a)
  rw [e] at eq
  exact fun _ hz => (eq _ hz).trans (I.t.striped I.hr _ _ _ _ _ hz)

theorem query_eq {I : Index} {X Y : Matrix} {q i : Nat}
    (he : Same (q*I.t.R^I.k) (I.lanes*I.t.D^I.k) Y X)
    {mem : Mem} (hm : Agrees (I.space q) mem (I.build X)) (hi : i < q) (a path : Nat) :
    Agrees I.lanes (I.query a path Y mem i).val (I.t.chain I.k path X i) := by
  intro z hz
  have hb : z/I.width < I.C := (Nat.div_lt_iff_lt_mul I.width_pos).mpr hz
  have ht := part_eq he (pack_at hm hi) hi hb a path _ (Nat.mod_lt z I.width_pos)
  simp only [Rule.pair_eta] at ht
  exact ht

theorem part_time (I : Index) (a path : Nat) (Y : Matrix) (row : Mem) (i b : Nat) :
    (I.part a path Y row i b).time + 64*(I.k+1) + 12*I.width ≤ I.unitTime a := by
  have ht := Base.query_time I.narrow (I.t.paths I.k path) I.s (I.cost a)
    (I.stripe Y i b) (view row (b*I.unitWords))
  rw [I.t.path_len] at ht
  exact Nat.add_le_add_right (Nat.add_le_add_right ht _) _

theorem time_bound (I : Index) (a : Nat) :
    I.time a ≤ (I.L.localCharge I.k (I.cost a) + 256*(I.k+1) + 38) *
      I.lanes * (2^I.k * I.g^I.k * I.r^I.s) := by
  let v := 2^I.k * I.L.volume I.k I.s
  have he : v = I.width * (2^I.k * I.g^I.k * I.r^I.s) := by
    simp only [v,Base.volume,(Base.split_raw I.split).2,width,Nat.mul_pow]
    change 2^I.k * (I.g^I.k * I.L.Z^I.k * I.r^I.s) = _
    ac_rfl
  have hw : I.width ≤ v := Nat.le_trans (Base.volume_ge I.narrow _ _)
    (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide)))
  have hp := Nat.lt_of_lt_of_le I.width_pos hw
  let l := I.L.localCharge I.k (I.cost a)
  have hb : I.L.time I.k I.s (I.cost a) ≤ (l+128*(I.k+1)+26)*v :=
    Nat.le_trans (Base.time_bound I.narrow _ _ _) (Nat.le_of_eq (by unfold l v; ac_rfl))
  have hc : I.unitTime a ≤ (l+192*(I.k+1)+38)*v := by
    unfold unitTime
    apply Nat.le_trans (Nat.add_le_add (Nat.add_le_add hb
      (Nat.le_mul_of_pos_right (64*(I.k+1)) hp)) (Nat.mul_le_mul_left 12 hw))
    exact Nat.le_of_eq (by grind)
  have hu := Nat.le_mul_of_pos_left (64*(I.k+1)*v) I.hc
  rw [time]
  apply Nat.le_trans (Nat.add_le_add (Nat.le_trans
    (Nat.le_mul_of_pos_right _ hp) hu) (Nat.mul_le_mul_left _ hc))
  rw [he,lanes]
  exact Nat.le_of_eq (by unfold l; grind)

end Index
end RangeMode.Bulk
