module

public import Interval.LiveRepair

@[expose] public section

namespace Interval.Live
open Direct
open Retention Score
variable {τ : Domain}


def block (w : Params) := 60000*line w

abbrev widths (B : Nat) (p q : Pool) (f : Fresh) : Weights :=
  fun v => outputs B (Compact.three p q f v)

def HeapOK (B : Nat) (p q : Pool) (f : Fresh) (A : List Nat) (heap : Nat) :=
  ∀ load, A.length ≤ load → ∃ z, Apply load (widths B p q f) z ∧ heap ≤ 4096*z

structure Paid (X : Times τ) (w : Params) (B : Nat) (p q : Pool) (f : Fresh)
    (A : List Nat) (fromCost allow : Nat) (v : Patch τ) : Prop where
  good : Sheet X q f A 0 (B+1) v.page
  time : v.work + block w * fromCost ≤ block w * (allow + Compact.Phi B q A)
  alloc : HeapOK B p q f A v.heap

def blank (τ : Domain) : Table τ := ⟨.run none,.run none⟩

def newInput (base : Rope τ) : Input τ := ⟨blank τ,base⟩

variable {X : Times τ} {B C : Nat} {p q l r : Pool} {f : Fresh}
  {A G L R : List Nat} {v : Patch τ} {w : Params} {s : Input τ} {base : Rope τ}
  {why : Nat → Prop} {a b : Nat} {old : Table τ} {x : Point τ}

theorem block_pos (w : Params) : 1 ≤ block w := by unfold block line; omega

theorem blank_ok {p : Pool} (reg : Regular (scan p) B) (h : ¬ Retention.high p) :
    Sheet X p f A 0 (B+1) (blank τ) := by
  have lo (x : Nat) (xb : x < B+1) : (scan p x).count < 2 :=
    Nat.lt_of_not_ge (fun eq => h (Nat.le_trans eq (reg.count (Nat.zero_le _) (Nat.le_of_lt_succ xb)).1))
  refine ⟨.run (by omega) trivial ?_,(fun _ => none),
    .run (by omega) trivial (fun _ _ _ => rfl),?_,(fun _ _ _ _ => rfl)⟩
  · intro x _ xb
    simp [tagVal,explicitMap,packed,lo x xb]
  · exact fun x _ xb hi => False.elim (Nat.not_le.mpr (lo x xb) hi)

theorem new_source (tight : Page X (explicitMap (baseOf f q)) 0 (B+1) base) :
    Source X q f (fun _ => none) (fun _ => none) 0 (B+1) (newInput base) :=
  ⟨.run (by omega) trivial (fun _ _ _ => rfl),.run (by omega) trivial (fun _ _ _ => rfl),
    (fun _ _ _ _ => rfl),tight⟩

theorem old_size (reg : Regular (scan p) B) (h : Sheet X p f G 0 (B+1) old) :
    cells old ≤ 2+6*outputs B p := by
  obtain ⟨M,sh,lab⟩ := h.mask
  have := sh.limit
  have := h.full.limit
  have := Compact.full_bound (m:=explicitMap p) reg (fun _ _ => rfl)
  have sm : (Compact.cuts M B).length ≤ 4*outputs B p :=
    Compact.sparse_bound reg (lab.closed reg)
  unfold cells
  omega

theorem base_size (reg : Regular (scan (baseOf f q)) B)
    (h : Page X (explicitMap (baseOf f q)) 0 (B+1) base) :
    runs base ≤ 1+2*outputs B (baseOf f q) := by
  have := h.limit
  have := Compact.full_bound (m:=explicitMap (baseOf f q)) reg (fun _ _ => rfl)
  omega

theorem Repaired.pay {prior allow size : Nat}
    (res : Repaired X w q f A B size why v)
    (reg : Regular (scan q) B) (high : Retention.high q) (pos : 0 < A.length)
    (small : size ≤ 3+6*(outputs B p+outputs B (baseOf f q)))
    (work : 1+tally why 0 B + prior ≤ allow + Compact.Phi B q A)
    (count : 1+tally why 0 B ≤ 8 + Compact.Phi B q A) :
    Paid X w B p q f A prior allow v := by
  obtain ⟨n,z,le,bulk,heap,cost⟩ := res.charged
  refine ⟨res.good,?_,?_⟩
  · have h := Nat.mul_le_mul_left (block w)
      (show n+prior ≤ allow + Compact.Phi B q A by omega)
    rw [Nat.mul_add] at h
    exact Nat.le_trans (Nat.add_le_add_right cost _) h
  · intro load cap
    exact ⟨_,.patch bulk (patch_charge reg A high (by omega) cap (Nat.le_trans le count)) small,heap⟩

end Interval.Live
