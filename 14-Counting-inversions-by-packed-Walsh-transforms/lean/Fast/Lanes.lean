module

public import Fast.Verify

@[expose] public section
namespace Fast.Tab

namespace Slice
variable (q : Slice)

def span := q.B*q.ell
def block := q.B*q.a

theorem span_pos : 0 < q.span := Nat.mul_pos q.Bp q.ep
theorem lane_count : q.lanes = q.s*q.span := by rw [lanes,M,span,Nat.mul_assoc]
theorem block_eq : q.block = q.span*q.h := by unfold block span a; ring
theorem block_row : q.s*q.block = q.W := by rw [block_eq,← Nat.mul_assoc,← lane_count,Wlane]
theorem block_pos : 0 < q.block := Nat.mul_pos q.Bp q.ap
theorem block_le : q.block ≤ q.W := q.block_row ▸ Nat.le_mul_of_pos_left q.block q.sp
theorem lanes_pos : 0 < q.lanes := Nat.mul_pos q.Mp q.ep
theorem lanes_le : q.lanes ≤ q.W := q.Wlane ▸ Nat.le_mul_of_pos_right q.lanes q.hp

def column (k : Fin q.lanes) : Fin q.s :=
  ⟨k.val/q.span, (Nat.div_lt_iff_lt_mul q.span_pos).mpr (by rw [← q.lane_count]; exact k.isLt)⟩

def laneIndex (j : Fin q.s) (k : Fin q.span) : Fin q.lanes :=
  ⟨j.val*q.span+k.val,by
    rw [q.lane_count]
    exact (Nat.add_lt_add_left k.isLt _).trans_le
      (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ j.isLt)⟩

theorem column_index (j : Fin q.s) (k : Fin q.span) :
    q.column (q.laneIndex j k) = j := by
  apply Fin.ext
  simp only [column,laneIndex,Nat.add_comm (j.val*q.span),Nat.add_mul_div_right _ _ q.span_pos,
    Nat.div_eq_of_lt k.isLt,zero_add]

def plain (x : ℕ) (k : Fin q.lanes) := get q.h x k.val
def lane (x : ℕ) (k : Fin q.lanes) := get (2*q.h) x k.val

def pack (f : Fin q.lanes → ℕ) := join (2*q.h) f
def loose (f : Fin q.lanes → ℕ) := join q.h f

theorem pack_lt {f : Fin q.lanes → ℕ} (h : ∀ i, f i < 2^(2*q.h)) :
    q.pack f < 2^(2*q.W) := by
  rw [q.Wlane,show 2*(q.lanes*q.h) = q.lanes*(2*q.h) by ring]
  exact join_lt h

theorem loose_lt {f : Fin q.lanes → ℕ} (h : ∀ i, f i < 2^q.h) :
    q.loose f < 2^q.W := by rw [q.Wlane]; exact join_lt h

theorem lane_pack {f : Fin q.lanes → ℕ} (h : ∀ i, f i < 2^(2*q.h)) (k : Fin q.lanes) :
    q.lane (q.pack f) k = f k := get_join h k

theorem plain_loose {f : Fin q.lanes → ℕ} (h : ∀ i, f i < 2^q.h) (k : Fin q.lanes) :
    q.plain (q.loose f) k = f k := get_join h k

theorem plain_lt (x : ℕ) (k : Fin q.lanes) : q.plain x k < q.s := get_lt _ _ _

theorem lane_lt (x : ℕ) (k : Fin q.lanes) : q.lane x k < q.base :=
  (get_lt _ _ _).trans_le (Nat.pow_le_pow_right (by decide) (show 2*q.h ≤ q.d by unfold d; omega))

def spread (x : ℕ) := q.pack (q.plain x)
def shrink (x : ℕ) := q.loose (fun k => q.lane x k % q.s)

theorem spread_good (x : ℕ) (k : Fin q.lanes) : q.plain x k < 2^(2*q.h) :=
  (q.plain_lt x k).trans_le (Nat.pow_le_pow_right (by decide) (by omega))

theorem spread_lt (x : ℕ) : q.spread x < 2^(2*q.W) := q.pack_lt (q.spread_good x)
theorem shrink_lt (x : ℕ) : q.shrink x < 2^q.W :=
  q.loose_lt (fun _ => Nat.mod_lt _ q.sp)

theorem lane_spread (x : ℕ) (k : Fin q.lanes) : q.lane (q.spread x) k = q.plain x k :=
  q.lane_pack (q.spread_good x) k

theorem plain_shrink (x : ℕ) (k : Fin q.lanes) : q.plain (q.shrink x) k = q.lane x k % q.s :=
  q.plain_loose (fun _ => Nat.mod_lt _ q.sp) k

def turn (i x : ℕ) :=
  join q.block (fun j : Fin q.s => get q.block x (i ^^^ j.val))

theorem turn_lt (i x : ℕ) : q.turn i x < 2^q.W := by
  rw [← q.block_row]
  exact join_lt (fun _ => get_lt _ _ _)

theorem turn_get (i x : ℕ) (j : Fin q.s) :
    get q.block (q.turn i x) j.val = get q.block x (i ^^^ j.val) :=
  get_join (f:=fun j : Fin q.s => get q.block x (i ^^^ j.val)) (fun _ => get_lt _ _ _) j

theorem plain_field (x : ℕ) (j : Fin q.s) (k : Fin q.span) :
    get q.h (get q.block x j.val) k.val = q.plain x (q.laneIndex j k) := by
  rw [q.block_eq,field_get]; rfl

end Slice

namespace Modulus
variable (q : Modulus)

def combine (a b x y : ℕ) := q.pack (fun k => q.gate a b (q.lane x k) (q.lane y k))

def twist (i j u : ℕ) := (q.normal * sign q.h q.p i j % q.p) * u % q.p
def phase (i x : ℕ) := q.pack (fun k => q.twist i (q.column k).val (q.lane x k))

theorem packed_mod (z : ℕ) : z % q.p < 2^(2*q.h) := (Nat.mod_lt _ q.pp).trans_le q.fit

theorem combine_lt (a b x y : ℕ) : q.combine a b x y < 2^(2*q.W) :=
  q.pack_lt (fun _ => q.packed_mod _)

theorem phase_lt (i x : ℕ) : q.phase i x < 2^(2*q.W) :=
  q.pack_lt (fun _ => q.packed_mod _)

theorem lane_combine (a b x y : ℕ) (k : Fin q.lanes) :
    q.lane (q.combine a b x y) k = q.gate a b (q.lane x k) (q.lane y k) :=
  q.lane_pack (fun _ => q.packed_mod _) k

theorem lane_phase (i x : ℕ) (k : Fin q.lanes) :
    q.lane (q.phase i x) k = q.twist i (q.column k).val (q.lane x k) :=
  q.lane_pack (fun _ => q.packed_mod _) k

theorem phase_cast (i : Fin q.s) (x : ℕ) (k : Fin q.lanes) :
    (q.lane (q.phase i.val x) k : ZMod q.p) =
      (q.normal:ZMod q.p) * ((sign q.h q.p (q.column k).val i.val:ZMod q.p) *
        (q.lane x k:ZMod q.p)) := by
  rw [q.lane_phase,twist,ZMod.natCast_mod,Nat.cast_mul,ZMod.natCast_mod,Nat.cast_mul,
    sign_eq (h:=q.h) i (q.column k),sign_eq (h:=q.h) (q.column k) i,dot_comm,mul_assoc]

end Modulus
end Fast.Tab
