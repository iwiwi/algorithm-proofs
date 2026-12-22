module

public import RangeMode.AgDenseRate

@[expose] public section

namespace RangeMode.AG
open RAM Machine

/-- The numerical meaning of all ring computations on an ordinary w-bit word. -/
def residue (w : Nat) (x : Int) : Nat := (x % (↑(2^w : Nat) : Int)).toNat

theorem residue_eq (w : Nat) (x : Int) : (residue w x : Int)=x % (↑(2^w : Nat) : Int) := by
  have hh : 0 < (2^w : Nat) := Nat.pow_pos (by decide)
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))

theorem residue_lt (w : Nat) (x : Int) : residue w x < 2^w := by
  have hh : 0 < (2^w : Nat) := Nat.pow_pos (by decide)
  have hi := Int.emod_lt_of_pos x (b:=(↑(2^w : Nat) : Int)) (by omega)
  rw [←residue_eq] at hi; omega

theorem residue_small {w : Nat} {x : Int} (hx : 0≤x) (hs : x < (↑(2^w : Nat) : Int)) :
    residue w x = x.toNat := by rw [residue,Int.emod_eq_of_lt hx hs]

theorem residue_nat (w x : Nat) : residue w x = x%2^w := by
  rw [residue,←Int.natCast_emod,Int.toNat_natCast]

theorem residue_add (w : Nat) (x y : Int) :
    Op.apply .add w (residue w x) (residue w y) = residue w (x+y) := by
  apply Int.ofNat_inj.mp
  change (↑((residue w x+residue w y)%2^w : Nat) : Int)=_
  rw [Int.natCast_emod,Int.natCast_add,residue_eq,residue_eq,residue_eq,←Int.add_emod]

theorem residue_mul (w : Nat) (x y : Int) :
    Op.apply .mul w (residue w x) (residue w y) = residue w (x*y) := by
  apply Int.ofNat_inj.mp
  change (↑((residue w x*residue w y)%2^w : Nat) : Int)=_
  rw [Int.natCast_emod,Int.natCast_mul,residue_eq,residue_eq,residue_eq,←Int.mul_emod]

theorem residue_sub (w : Nat) (x y : Int) :
    Op.apply .sub w (residue w x) (residue w y) = residue w (x-y) := by
  have hh : residue w y ≤ residue w x+2^w := by have := residue_lt w y; omega
  apply Int.ofNat_inj.mp
  change (↑((residue w x+2^w-residue w y)%2^w : Nat) : Int)=_
  rw [Int.natCast_emod,Int.ofNat_sub hh,Int.natCast_add,
    show (residue w x : Int)+(↑(2^w : Nat) : Int)-residue w y=
      ((residue w x : Int)-residue w y)+(↑(2^w : Nat) : Int) by omega,
    Int.add_emod_right,residue_eq,residue_eq,residue_eq,←Int.sub_emod]

variable {I J : Type} {e : Env I} {g : Env J} {f : J → I}
  {x y : I → Int} {n t : I → Nat}

def RingEval (e : Env I) (x : I → Int) (t : I → Nat) :=
  Eval e (fun i => residue (e.a i).w (x i)) t

def RingKnow (e : Env I) (x : I → Int) := RingEval e x (fun _ => 0)

theorem RingEval.pull (h : RingEval e x t) (hf : Refines e g f) :
    RingEval g (fun j => x (f j)) (fun j => t (f j)) :=
  (Eval.pull h hf).congr (fun _ => by rw [hf.same])

theorem RingKnow.pull (h : RingKnow e x) (hf : Refines e g f) :
    RingKnow g (fun j => x (f j)) := RingEval.pull h hf

theorem RingEval.congr (h : RingEval e x t) (he : ∀ i, x i=y i) :
    RingEval e y t := funext he ▸ h

theorem RingKnow.congr (h : RingKnow e x) (he : ∀ i, x i=y i) :
    RingKnow e y := funext he ▸ h

theorem RingKnow.add (h : RingKnow e x) (k : RingKnow e y) :
    RingKnow e (fun i => x i+y i) := Know.op h k .add (fun _ _ _ => residue_add ..)

theorem RingKnow.mul (h : RingKnow e x) (k : RingKnow e y) :
    RingKnow e (fun i => x i*y i) := Know.op h k .mul (fun _ _ _ => residue_mul ..)

theorem RingKnow.sub (h : RingKnow e x) (k : RingKnow e y) :
    RingKnow e (fun i => x i-y i) := Know.op h k .sub (fun _ _ _ => residue_sub ..)

theorem Eval.residueNat (h : Eval e n t) : RingEval e (fun i => (n i : Int)) t := by
  apply Eval.withActive
  apply (h.cut _).congr
  intro j
  rw [residue_nat,Nat.mod_eq_of_lt]
  exact h.active _ j.property

theorem Know.residueNat (h : Know e n) : RingKnow e (fun i => (n i : Int)) :=
  Eval.residueNat h

theorem Integer.residue (h : Integer e x) : RingKnow e x :=
  (h.pos.residueNat.sub h.neg.residueNat).congr (fun _ => by omega)

end RangeMode.AG
