module

public import Interval.LiveCharge

@[expose] public section

namespace Interval.Live
open Direct
open Retention Score
variable {τ : Domain}


def skip (τ : Domain) : Patch τ := ⟨blank τ,0,0⟩

def freshPage (w : Params) (x : Point τ) (base : Rope τ) (u v : Face τ)
    (high : Bool) : Patch τ :=
  if high then Live.repair w x (joinTest u v) (joinCost u v) (newInput base)
  else skip τ

def editPage (w : Params) (x : Point τ) (old : Table τ) (base : Rope τ)
    (u v : Face τ) (y : Point τ) (high : Bool) : Patch τ :=
  if high then
    Live.repair w x (updateTest old.full y (joinTest u v))
      (updateCost old.full y (joinCost u v)) ⟨old,base⟩
  else skip τ

variable {X : Times τ} {B C : Nat} {p q l r : Pool} {f : Fresh}
  {A G L R : List Nat} {u v : Face τ} {w : Params} {base : Rope τ}
  {old : Table τ} {x y : Point τ} {high : Bool}

theorem zero_charge (k a : Nat) : 0 + k*0 ≤ k*a := by omega

theorem zero_heap (k : Nat) (p : Weights) (n : Nat) :
    ∃ z, Apply n p z ∧ 0 ≤ k*z := ⟨0,.skip,Nat.zero_le _⟩

theorem skip_ok (reg : Regular (scan q) B) (h : ¬Retention.high q)
    (a : Nat) : Paid X w B p q f A 0 a (skip τ) :=
  ⟨blank_ok reg h, zero_charge (block w) (a + Compact.Phi B q A),
    fun _ _ => zero_heap _ _ _⟩

theorem Pair.fresh (j : Pair X (x.val X) C l r f L R u v)
    (world : World w X) (ok : x.Ok X)
    (lu : FastFace w u) (rv : FastFace w v)
    (ord : Sorted (l++r)) (oldReg : Regular (scan (baseOf f (l++r))) (x.val X))
    (src : Page X (explicitMap (baseOf f (l++r))) 0 (x.val X+1) base)
    (mem : L++R ⊆ A) (pos : 0 < A.length) (check : high = true ↔ Retention.high (l++r)) :
    Paid X w (x.val X) [] (l++r) f A 0 3 (freshPage w x base u v high) := by
  unfold freshPage
  split
  next tall =>
    have res := (j.correct mem).repair_ok world ok ord (new_source src)
      (fun a b => Nat.le_trans (join_le lu rv a b) (Nat.mul_le_mul_right _ (by decide)))
    have small := base_size oldReg src
    have bill := Compact.build_bill (A:=A) j.rl j.rp
    apply res.pay j.rp (check.mp tall) pos
    · simp only [newInput,Input.size,cells,blank,runs]; omega
    · omega
    · omega
  next low => exact skip_ok j.rp (mt check.mpr low) _

theorem Pair.edit (j : Pair X (x.val X) C l r f L R u v)
    (world : World w X) (ok : x.Ok X)
    (lu : FastFace w u) (rv : FastFace w v)
    (ord : Sorted (l++r)) (oldReg : Regular (scan (baseOf f (l++r))) (x.val X))
    (src : Page X (explicitMap (baseOf f (l++r))) 0 (x.val X+1) base)
    (mem : L++R ⊆ A) (pos : 0 < A.length) (check : high = true ↔ Retention.high (l++r))
    (prev : Sheet X p f G 0 (x.val X+1) old)
    (prior : Sorted p) (sub : l++r ⊆ p) (real : y.Real X)
    (ch : Change (x.val X) p (l++r) (imageOf p G) (imageOf (l++r) A) (y.val X))
    (gone : ¬Retention.high (l++r) → Compact.Phi (x.val X) p G = 0) :
    Paid X w (x.val X) p (l++r) f A (Compact.Phi (x.val X) p G) 12
      (editPage w x old base u v y high) := by
  unfold editPage
  split
  next tall =>
    obtain ⟨M,mask,valid⟩ := prev.mask
    have tag : ValidMask (x.val X) p f G M :=
      fun _ xb => valid.ok _ (Nat.zero_le _) (Nat.lt_succ_of_le xb)
    have cost := Tick.bound world ok prev.full.valid
    have src' : Source X (l++r) f (explicitMap p) M 0 (x.val X+1) ⟨old,base⟩ :=
      ⟨prev.full,mask,valid.flat,src⟩
    have cert := update_correct real (old:=old.full) prev.full.valid tag prior sub ch
      (j.correct mem)
    have res := cert.repair_ok world ok ord src' (update_le cost lu rv y)
    apply res.pay j.rp (check.mp tall) pos
    · have := base_size oldReg src
      have := old_size ch.prior prev
      simp only [Input.size]; omega
    · have gain := tall_gain ch.prior ch.persist (h:=scan (l++r)) (y:=y.val X)
        (fun x le ne => (ch.steady x le ne).1)
      have := Compact.deletion_bill (ks:=imageOf p G) (ts:=imageOf (l++r) A)
        (y:=y.val X) ch.prior j.rl j.rp
      unfold Compact.Phi
      omega
    · have cut : tally (added (scan p) (scan (l++r)) (imageOf p G) (imageOf (l++r) A))
          0 (x.val X) ≤ Compact.Phi (x.val X) (l++r) A :=
        Score.mono (Nat.zero_le _) (fun _ _ _ h => h.1)
      have := Compact.deletion_bill (ks:=imageOf p G) (ts:=imageOf (l++r) A)
        (y:=y.val X) ch.prior j.rl j.rp
      omega
  next low =>
    rw [gone (mt check.mpr low)]
    exact skip_ok j.rp (mt check.mpr low) _

end Interval.Live
