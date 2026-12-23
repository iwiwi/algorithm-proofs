module

public import Fast.Slice

@[expose] public section
namespace Fast.Tab

namespace Slice
variable (q : Slice)
def size := q.slots q.maxG
def tw := q.size*q.d
def tapes := 2^q.tw
def descriptions := 2^(5*q.tw)

theorem pos_size : 0 < q.size := by unfold size slots; omega
theorem pos_tw : 0 < q.tw := Nat.mul_pos q.pos_size q.dp
theorem tw_lt : 5*q.tw < q.D := q.slot_bits (Nat.le_refl _)
theorem size_lt : q.size < q.base := q.gate_space (le_refl _)
theorem s_size : q.s < q.size := by unfold size slots; omega
theorem g_size : q.maxG < q.size := by unfold size slots; omega

def atSlot (c a i : ℕ) := get q.d (get q.tw c a) i
def wire (x i : ℕ) := get q.d x i

theorem slot_lt (c a i : ℕ) : q.atSlot c a i < q.base := get_lt _ _ _
theorem wire_lt (x i : ℕ) : q.wire x i < q.base := get_lt _ _ _

/-- Store the two sources, two coefficients and output indices in separate
columns of the same description. -/
def describe (t : Fin 5 → ℕ → ℕ) :=
  join q.tw (fun a => join q.d (fun i : Fin q.size => t a i.val))

theorem describe_lt (t : Fin 5 → ℕ → ℕ) (ht : ∀ a i, t a i < q.base) :
    q.describe t < q.descriptions :=
  join_lt (fun _ => join_lt (fun _ => ht _ _))

theorem at_describe (t : Fin 5 → ℕ → ℕ) (ht : ∀ a i, t a i < q.base)
    (a : Fin 5) {i : ℕ} (hi : i < q.size) :
    q.atSlot (q.describe t) a.val i = t a i := by
  have h (a : Fin 5) : join q.d (fun j : Fin q.size => t a j.val) < 2^q.tw :=
    join_lt (fun _ => ht _ _)
  unfold atSlot describe
  rw [get_join h]
  exact get_join (f:=fun j : Fin q.size => t a j.val) (fun _ => ht _ _) ⟨i,hi⟩

def ordered (g c : ℕ) :=
  (∀ i : Fin g, q.atSlot c 0 i.val < q.s+1+i.val ∧ q.atSlot c 1 i.val < q.s+1+i.val) ∧
  (∀ j : Fin q.s, q.atSlot c 4 j.val < q.slots g)

instance (g c : ℕ) : Decidable (q.ordered g c) := by unfold ordered; infer_instance

end Slice

namespace Modulus
variable (q : Modulus)

def gate (a b u v : ℕ) := (a*u+b*v)%q.p

def inputAt (x i : ℕ) := q.wire x i % q.p

def resultAt (x i : ℕ) :=
  (∑ j : Fin q.s, sign q.h q.p i j.val * q.inputAt x j.val) % q.p

/-- The exact integer verifier used during search. -/
def traceOK (g c x y : ℕ) :=
  q.wire y 0 = 0 ∧
  (∀ i : Fin q.s, q.wire y (i.val+1) = q.inputAt x i.val) ∧
  (∀ i : Fin g, q.wire y (q.s+1+i.val) =
    q.gate (q.atSlot c 2 i.val) (q.atSlot c 3 i.val)
      (q.wire y (q.atSlot c 0 i.val)) (q.wire y (q.atSlot c 1 i.val))) ∧
  (∀ j : Fin q.s, q.wire y (q.atSlot c 4 j.val) = q.resultAt x j.val)

instance (g c x y : ℕ) : Decidable (q.traceOK g c x y) := by unfold traceOK; infer_instance

def accepts (g c : ℕ) :=
  q.ordered g c ∧ ∀ x : Fin q.tapes, ∃ y : Fin q.tapes, q.traceOK g c x.val y.val

instance (g c : ℕ) : Decidable (q.accepts g c) := by unfold accepts; infer_instance

def input (x : ℕ) (j : Fin q.s) : ZMod q.p := ↑(q.inputAt x j.val)

theorem resultAt_eq (x : ℕ) (i : Fin q.s) :
    q.resultAt x i.val = (Mat.act (raw (ZMod q.p) q.h) (q.input x) i).val := by
  rw [resultAt,← ZMod.val_natCast,Nat.cast_sum]
  congr 1
  apply Fintype.sum_congr
  intro j
  rw [Nat.cast_mul,sign_eq (h:=q.h) i j]
  rfl

theorem gate_eq (a b : ℕ) (u v : ZMod q.p) :
    q.gate a b u.val v.val = ((a:ZMod q.p)*u + (b:ZMod q.p)*v).val := by
  rw [gate,← ZMod.val_natCast,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,
    ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]

theorem original (v : Fin q.s → ZMod q.p) : ∃ x : Fin q.tapes, q.input x.val = v := by
  have h (i : Fin q.s) : (v i).val < 2^q.d := (v i).val_lt.trans q.pbase
  let x := join q.d (fun j => (v j).val)
  have he : x < q.tapes := lt_of_lt_of_le (join_lt h) (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_right _ q.s_size.le))
  refine ⟨⟨x,he⟩,?_⟩
  funext i
  change (↑(get q.d x i.val % q.p):ZMod q.p) = _
  rw [ZMod.natCast_mod,get_join h,ZMod.natCast_zmod_val]

end Modulus
end Fast.Tab
