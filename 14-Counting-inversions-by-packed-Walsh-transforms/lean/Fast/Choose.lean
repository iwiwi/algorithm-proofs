module

public import Fast.Witness
public import Mathlib.NumberTheory.Bertrand

@[expose] public section
namespace Fast.Tab

namespace Slice
variable (q : Slice)

def suitable (p : ℕ) := p.Prime ∧ q.s < p ∧ p ≤ 2*q.s
instance (p : ℕ) : Decidable (q.suitable p) := by unfold suitable; infer_instance

theorem exists_field : ∃ p, q.suitable p := Nat.exists_prime_lt_and_le_two_mul q.s q.sp.ne'

def field : Modulus :=
  let h := Nat.find_spec q.exists_field
  ⟨q,Nat.find q.exists_field,h.1,h.2.1,h.2.2⟩

theorem field_spec : q.suitable q.field.p := Nat.find_spec q.exists_field
theorem field_min {p : ℕ} (h : q.suitable p) : q.field.p ≤ p := Nat.find_min' q.exists_field h

end Slice

namespace Modulus
variable (q : Modulus)

def possible (g : ℕ) := ∃ c : Fin q.descriptions, q.accepts g c.val
instance (g : ℕ) : Decidable (q.possible g) := by unfold possible; infer_instance

theorem exists_possible : ∃ g, q.possible g := by
  obtain ⟨g,_,_,h⟩ := q.exists_valid (z:=q.h) (Nat.lt_two_pow_self.le.trans
    (Nat.pow_le_pow_right (by decide) (by omega)))
  exact ⟨g,h⟩

def gates := Nat.find q.exists_possible
theorem gates_spec : q.possible q.gates := Nat.find_spec q.exists_possible
theorem gates_min {g : ℕ} (h : q.possible g) : q.gates ≤ g :=
  Nat.find_min' q.exists_possible h

theorem gate_cost {z : ℕ} (hz : q.h ≤ 2^(2*z)) :
    q.gates ≤ q.maxG ∧ q.gates ≤ q.s*Cascade.best z := by
  obtain ⟨g,hg,hg',h⟩ := q.exists_valid hz
  exact ⟨(q.gates_min h).trans hg,(q.gates_min h).trans hg'⟩

theorem gates_le : q.gates ≤ q.maxG :=
  (q.gate_cost (z:=q.h) (Nat.lt_two_pow_self.le.trans
    (Nat.pow_le_pow_right (by decide) (by omega)))).1

theorem exists_code : ∃ c, q.accepts q.gates c := by
  obtain ⟨c,hc⟩ := q.gates_spec
  exact ⟨c.val,hc⟩

def program := Nat.find q.exists_code
theorem accepted : q.accepts q.gates q.program := Nat.find_spec q.exists_code
theorem program_min {c : ℕ} (h : q.accepts q.gates c) : q.program ≤ c :=
  Nat.find_min' q.exists_code h
theorem program_lt : q.program < q.descriptions := by
  obtain ⟨c,hc⟩ := q.gates_spec
  exact (q.program_min hc).trans_lt c.isLt

theorem s_ne : (q.s:ZMod q.p) ≠ 0 := by
  rw [Ne,ZMod.natCast_eq_zero_iff]
  exact fun hd => (Nat.le_of_dvd q.sp hd).not_gt q.large

theorem exists_inv : ∃ i, i*q.s % q.p = 1 := by
  refine ⟨((q.s:ZMod q.p)⁻¹).val,?_⟩
  rw [← ZMod.val_natCast,Nat.cast_mul,ZMod.natCast_zmod_val,inv_mul_cancel₀ q.s_ne,ZMod.val_one]

def normal := Nat.find q.exists_inv

theorem normal_spec : q.normal*q.s % q.p = 1 := Nat.find_spec q.exists_inv
theorem normal_min {i} (h : i*q.s % q.p = 1) : q.normal ≤ i := Nat.find_min' q.exists_inv h

theorem normal_lt : q.normal < q.p := by
  apply lt_of_le_of_lt (q.normal_min (i:=q.normal%q.p) _) (Nat.mod_lt _ q.pp)
  rw [Nat.mod_mul_mod,q.normal_spec]

theorem normalized : (q.normal:ZMod q.p) * q.s = 1 := by
  rw [← Nat.cast_mul,← ZMod.natCast_mod,q.normal_spec,Nat.cast_one]

end Modulus
end Fast.Tab
