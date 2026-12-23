module

public import Std

@[expose] public section

/-!
# Exact affine target weights

Geometric comparisons use unscaled distances. The target range
query and the final maximum use the full integer affine score.
-/

namespace Diameter

structure Reward (X : Type) where
  scale : Nat
  extra : X → Int
  label : X → Nat
  wanted : X → Nat
  penalty : Nat

namespace Reward

variable {X Y : Type} {H : Nat} (r : Reward X)

def plain (s : Nat) (f : X → Int) : Reward X := ⟨s,f,fun _ => 0,fun _ => 0,0⟩
def units (f : X → Int) := plain 1 f
def along (f : Y → X) : Reward Y :=
  ⟨r.scale,r.extra ∘ f,r.label ∘ f,r.wanted ∘ f,r.penalty⟩
def discount (want : Nat) (y : X) : Int := if r.label y = want then 0 else r.penalty
def atLabel (want : Nat) := plain r.scale (fun y => r.extra y - r.discount want y)
def fromSource (x : X) := r.atLabel (r.wanted x)
def gain (a : Int) := (r.scale : Int) * a
def value (x : X) (a : Int) := r.gain a + r.extra x

def span (H : Nat) := (H+1)*H

structure Bounds (r : Reward X) (H : Nat) : Prop where
  scale : r.scale ≤ H+1
  extra : ∀ x, (r.extra x).natAbs ≤ H
  reduced : ∀ x, (r.extra x - (r.penalty : Int)).natAbs ≤ H
  label : ∀ x, r.label x ≤ H

theorem plain_bounds (s : Nat) (f : X → Int) (a : s ≤ H+1) (h : ∀ x, (f x).natAbs ≤ H) :
    (plain s f).Bounds H :=
  ⟨a,h,by simpa only [plain,Int.natCast_zero,Int.sub_zero] using h,fun _ => Nat.zero_le _⟩

theorem unit_bounds (f : X → Int) (h : ∀ x, (f x).natAbs ≤ H) :
    (units f).Bounds H := plain_bounds 1 f (Nat.succ_le_succ (Nat.zero_le _)) h

@[simp] theorem unit_value (f : X → Int) (x : X) (a : Int) : (units f).value x a = a+f x := by
  simp [value,gain,units,plain]

variable {r}

theorem Bounds.along (b : r.Bounds H) (f : Y → X) : (r.along f).Bounds H :=
  ⟨b.scale,fun x => b.extra (f x),fun x => b.reduced (f x),fun x => b.label (f x)⟩

theorem Bounds.atLabel (b : r.Bounds H) (want : Nat) : (r.atLabel want).Bounds H := by
  apply plain_bounds _ _ b.scale
  intro y
  unfold discount
  split
  · rw [Int.sub_zero]; exact b.extra _
  exact b.reduced _

theorem Bounds.more {M : Nat} (b : r.Bounds H) (e : H ≤ M) : r.Bounds M :=
  ⟨Nat.le_trans b.scale (Nat.succ_le_succ e),fun x => Nat.le_trans (b.extra x) e,
   fun x => Nat.le_trans (b.reduced x) e,fun x => Nat.le_trans (b.label x) e⟩

theorem at_value (r : Reward X) (want : Nat) (y : X) (a : Int) :
    (r.atLabel want).value y a = r.value y a - r.discount want y :=
  (Int.add_sub_assoc _ _ _).symm

@[simp] theorem plain_from (s : Nat) (f : X → Int) (x : X) :
    (plain s f).fromSource x = plain s f := by
  simp [fromSource,atLabel,plain,discount]

@[simp] theorem unit_from (f : X → Int) (x : X) : (units f).fromSource x = units f :=
  plain_from ..

theorem add (r : Reward X) (x : X) (a b : Int) :
    r.value x (a+b) = r.gain a + r.value x b := by
  rw [value,value,gain,gain,gain,Int.mul_add,Int.add_assoc]

theorem nondec (r : Reward X) (x : X) {a b : Int} (le : a ≤ b) :
    r.value x a ≤ r.value x b :=
  Int.add_le_add_right (Int.mul_le_mul_of_nonneg_left le (Int.natCast_nonneg _)) _

theorem span_ge (H : Nat) : H ≤ span H := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)

theorem Bounds.range (b : r.Bounds H) (x : X) {d : Int}
    (l : -(H : Int) ≤ d) (u : d ≤ (H : Int)+(H : Int)) :
    -2*(span H : Int) ≤ r.value x d ∧ r.value x d ≤ 3*(span H : Int) := by
  have s : (r.scale : Int)*(H : Int) ≤ (span H : Int) := by
    rw [← Int.natCast_mul]
    exact Int.ofNat_le.mpr (Nat.mul_le_mul_right H b.scale)
  have e := b.extra x
  have v := span_ge H
  have a := Int.mul_le_mul_of_nonneg_left l (Int.natCast_nonneg r.scale)
  have c := Int.mul_le_mul_of_nonneg_left u (Int.natCast_nonneg r.scale)
  rw [Int.mul_neg] at a
  rw [Int.mul_add] at c
  unfold value gain
  omega

end Reward
end Diameter
