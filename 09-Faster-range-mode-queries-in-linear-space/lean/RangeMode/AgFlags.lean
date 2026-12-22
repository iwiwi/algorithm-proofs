module

public import RangeMode.AgSchedule

@[expose] public section

namespace RangeMode.AG
open Thin Digits Probe Packed Deep Fringe Ladder

variable {I J : Type} {e : Env I} {g : Env J} {f : J → I} {b c : I → Bool}
  {x y z t : I → Nat}

def Flag (e : Env I) (b : I → Bool) := Know e (fun i => bit (b i))

theorem Flag.pull (h : Flag e b) (hf : Refines e g f) : Flag g (fun i => b (f i)) :=
  Know.pull (x:=fun i => bit (b i)) h hf

theorem Flag.congr (h : Flag e b) (he : ∀ i, b i=c i) : Flag e c := funext he ▸ h

theorem Flag.int (h : Flag e b) : RingKnow e (fun i => (bit (b i) : Int)) :=
  Know.residueNat h

theorem Flag.and (h : Flag e b) (k : Flag e c) : Flag e (fun i => b i && c i) := by
  apply (Know.min h k).congr
  intro i
  dsimp only
  cases b i <;> cases c i <;> rfl

theorem Flag.or (h : Flag e b) (k : Flag e c) : Flag e (fun i => b i || c i) := by
  apply (Know.max h k).congr
  intro i
  dsimp only
  cases b i <;> cases c i <;> rfl

theorem Flag.le (he : Room e) (hx : Know e x) (hy : Know e y) :
    Flag e (fun i => decide (x i≤y i)) := by
  apply (hx.leIf hy he.one (Know.zero _)).congr
  intro i; simp [bit]

theorem Flag.lt (he : Room e) (hx : Know e x) (hy : Know e y) :
    Flag e (fun i => decide (x i<y i)) := by
  apply (hx.ltIf hy he.one (Know.zero _)).congr
  intro i; simp [bit]

theorem Flag.eq (he : Room e) (hx : Know e x) (hy : Know e y) :
    Flag e (fun i => decide (x i=y i)) := by
  apply (hx.eqIf hy he.one (Know.zero _)).congr
  intro i; simp [bit]

theorem Flag.choose (h : Flag e b) (hx : Know e x) (hy : Know e y) :
    Know e (fun i => if b i then x i else y i) := by
  apply (Know.eqIf h (Know.zero _) hy hx).congr
  intro i; cases b i <;> simp [bit]

theorem Know.floorMul (hx : Know e x) (hy : Know e y) :
    Know e (fun i => y i*(x i/y i)) := by
  apply (hx.sub (hx.mod hy)).congr
  intro i; have := Nat.mod_add_div (x i) (y i); omega

theorem Know.floorDiv (hx : Know e x) (hy : Know e y) :
    Know e (fun i => (x i/y i)*y i) :=
  (hx.floorMul hy).congr (fun _ => Nat.mul_comm ..)

end RangeMode.AG
