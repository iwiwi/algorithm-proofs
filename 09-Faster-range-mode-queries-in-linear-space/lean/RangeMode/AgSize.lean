module

public import RangeMode.AgFactors

@[expose] public section

namespace RangeMode.AG
open Thin Digits Probe Packed Deep Fringe Ladder

def bits (a : Band.Params) := 20*a.L
def lim (a : Band.Params) := 2^(bits a)

theorem cat {w n k : Nat} {a b : Mem} (ha : Fine.Bounded w n a) (hb : Fine.Bounded w k b) :
    Fine.Bounded w (n+k) (Thin.append n a b) := Fine.split_bound.mpr ⟨ha,hb⟩

theorem array {w n k : Nat} {f : Nat → Mem} (h : ∀ i<n, Fine.Bounded w k (f i)) :
    Fine.Bounded w (n*k) (pack k f) := by
  intro i hi
  have hp := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hi)
  exact h _ ((Nat.div_lt_iff_lt_mul hp).mpr hi) _ (Nat.mod_lt i hp)

theorem wide_cat {w : Nat} {a b : Mem} (n : Nat) (ha : Fine.Fits w a) (hb : Fine.Fits w b) :
    Fine.Fits w (Thin.append n a b) := Fine.cat n ha hb

theorem wide_array {w k : Nat} {f : Nat → Mem} (h : ∀ i, Fine.Fits w (f i)) :
    Fine.Fits w (pack k f) := fun _ => h _ _

theorem restrict {w : Nat} {m : Mem} (n : Nat) (h : Fine.Fits w m) :
    Fine.Bounded w n m := fun i _ => h i

theorem large (a : Band.Params) : 13≤a.L := by
  have := a.ord
  have := a.ample
  have := a.tp
  unfold Band.Params.L; omega

theorem within {a : Band.Params} {i : Nat} (h : i≤19*a.L) : 2^i<lim a :=
  Nat.pow_lt_pow_right (by decide) (by unfold bits; have := large a; omega)

theorem limbs {a : Band.Params} {k : Nat} (h : k≤19) : a.N^k<lim a := by
  rw [Band.Params.N,←Nat.pow_mul,Nat.mul_comm]
  exact within (Nat.mul_le_mul_right _ h)

theorem withinN (a : Band.Params) : a.N<lim a :=
  within (by omega)

theorem withinW (a : Band.Params) : 8192*a.W<lim a := by
  have hv : a.V ≤ a.Q := Nat.pow_le_pow_right (by decide) (by omega)
  have hu : a.W≤a.N*a.N := Nat.mul_le_mul a.QN (Nat.le_trans hv a.QN)
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 8192 hu)
  change 2^13*(2^a.L*2^a.L)<_
  rw [←Nat.pow_add,←Nat.pow_add]
  exact within (by have := large a; omega)

theorem headroom (a : Band.Params) : 8192*a.N<lim a :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 8192 a.NW) (withinW a)

theorem small_z {a : Band.Params} {i : Nat} (h : i≤1024) : a.Z^i < lim a :=
  Nat.lt_of_le_of_lt (a.constant h) (by have := withinW a; omega)

theorem champion_le (f : Nat → Nat) (n : Nat) : Directory.champion f n ≤ n := by
  cases n with
  | zero => exact Nat.le_refl 0
  | succ n => exact Nat.le_of_lt (Directory.champion_spec (Nat.succ_pos n) _).1

theorem memberD {xs : List Nat} {c : Nat} (hc : 0<c)
    (h : ∀ i∈xs, i<c) (j : Nat) : xs[j]?.getD 0<c := by
  cases he : xs[j]? with
  | none => exact hc
  | some x => exact h x (List.mem_of_getElem? he)

theorem nat_word {w x : Nat} (h : x < 2^w) : (x : Int).natAbs < 2^w := h

theorem storage_slot {m : Nat} {w : Nat → Nat} {i : Nat} (hi : i<m) :
    w i ≤ storage m w := by
  have := Fine.small_offset (k:=w) (show i+1≤m from hi)
  rw [total] at this
  unfold storage; omega

theorem whole {w n : Nat} {k : Nat → Nat} {m : Nat → Mem} (h : storage n k < 2^w)
    (p : ∀ i<n, Fine.Fits w (m i)) : Fine.Fits w (assemble n k m) := by
  have aux (u : Nat) (hu : u≤n) : Fine.Fits w (Ladder.concat k m u) := by
    induction u with
    | zero => intro i; exact Nat.pow_pos (by decide)
    | succ u ih =>
      rw [Ladder.concat]
      exact Fine.cat _ (ih (by omega)) (p _ hu)
  intro i
  rw [assemble,Thin.append]
  split
  · rename_i hi
    exact nat_word (Nat.lt_of_le_of_lt (Fine.small_offset (Nat.le_of_lt hi))
      (by unfold storage at h; omega))
  exact aux n (Nat.le_refl _) _

end RangeMode.AG
