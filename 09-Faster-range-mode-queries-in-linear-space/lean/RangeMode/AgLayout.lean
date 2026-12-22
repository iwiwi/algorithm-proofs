module

public import RangeMode.AgPayload

@[expose] public section

namespace RangeMode.AG
open Thin Digits Probe Packed Deep Fringe Ladder

open RAM

def sign (x : Int) : Nat := if x < 0 then 1 else 0
def signed (mag neg : Nat) : Int := if neg = 1 then -(mag : Int) else mag

theorem sign_le (x : Int) : sign x ≤ 1 := by unfold sign; split <;> decide

theorem recover (x : Int) : signed x.natAbs (sign x) = x := by
  unfold signed sign
  split <;> simp <;> omega

/-- Interleaved magnitude and sign words. The user key may fill a word. -/
def image (d : Fine.Data) : Tape := fun j =>
  let x := Fine.read d (j/2)
  if j%2=0 then x.natAbs else sign x

def agrees (d : Fine.Data) (m : Tape) (k : Nat) : Prop :=
  ∀ j<2*d.size, m (k+j) = image d j

def fetch (m : Tape) (k n i : Nat) :=
  if i<n then signed (m (k+2*i)) (m (k+(2*i+1))) else 0

theorem image_small {w : Nat} {d : Fine.Data} (hw : 0<w) (h : Fine.Fits w (Fine.read d)) :
    Small w (image d) := by
  intro j
  simp only [image]
  split
  · exact h _
  exact Nat.lt_of_le_of_lt (sign_le _) (Nat.one_lt_two_pow (by omega))

theorem image_even (d : Fine.Data) (i : Nat) : image d (2*i) = (Fine.read d i).natAbs := by
  unfold image
  rw [Nat.mul_div_cancel_left _ (by decide),Nat.mul_mod_right]
  rfl

theorem image_odd (d : Fine.Data) (i : Nat) : image d (2*i+1) = sign (Fine.read d i) := by
  unfold image
  rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega]
  rfl

theorem fetched {m : Tape} {k : Nat} {d : Fine.Data} (h : agrees d m k) :
    fetch m k d.size = Fine.read d := by
  funext i
  unfold fetch
  split
  · rw [h _ (by omega),h _ (by omega),image_even,image_odd,recover]
  rw [Fine.read,Array.getElem?_eq_none (by omega)]
  rfl

theorem layout {A : List Nat} {c : Bulk.Core} {a : Band.Params}
    (h : Fine.Linked c A.length a) (keys : ∀ x ∈ A, x<2^Concrete.width A.length) :
    let n := A.length
    let d := Fine.data a.board A
    12*n + 2*d.size + a.board.header + 1 ≤ 11660*n ∧
    11660*n < 2^Concrete.width n ∧
    Small (Concrete.width n) (image d) ∧
    ∀ m k, agrees d m k → fetch m k d.size = Fine.read d := by
  intro n d
  have he : d.size+a.board.header+12*n+1≤5830*n := Fine.extent h
  refine ⟨by omega,?_,image_small (by unfold Concrete.width words; omega) (payload h keys),
    fun _ _ hm => fetched hm⟩
  rw [word h]
  have hx : n<a.N := by rw [Band.Params.N,h.schedule.top]; exact Nat.lt_log2_self
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul (show 11660≤2^14 by decide) (Nat.le_of_lt hx))
  change 2^14*2^a.L < _
  rw [←Nat.pow_add]
  exact within (by have := large a; omega)

end RangeMode.AG
