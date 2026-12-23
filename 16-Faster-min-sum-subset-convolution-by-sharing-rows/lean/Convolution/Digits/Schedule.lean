module

public import Convolution.Digits.Short

@[expose] public section
set_option autoImplicit false
set_option cleanup.letToHave false

/-! One finite schedule per fixed number of levels. Direct enumeration
is confined to n ≤ 16. The test and conversion from flat arrays are
charged on all inputs. -/

namespace MSSC.Heavy

variable {I : Type} {p : I → Input}

def tiny (j : Nat) (h : ∀ i, (p i).n ≤ 16) :
    Act (fun i => scale (p i)) (Chunks.speed p) (fun i => (p i).data)
      (fun i => encode (p i).n (p i).solve) (fun i => allowance j (p i)) := by
  let x i := (p i).data
  have d : Param (fun i => scale (p i)) x (Chunks.dim p) := ⟨(Fast.id _).fst,dimension⟩
  have u := Wide.slice (p:=p) (Fast.id x) d (Known.nil x)
    (fun i => Nat.zero_add (p i).n)
  apply Work.act
  refine (u.change ?_).budget ?_
  · intro i; simp [encode,cube]
  · apply ((Within.refl _ _).factor (.const (3^16))).mono
    intro i
    change ((p i).b+1)*1*3^(p i).n ≤ allowance j (p i)*3^16
    rw [Nat.mul_one]
    exact Nat.mul_le_mul (Nat.le_trans (one j (p i).n (p i).b) (Nat.le_mul_of_pos_right _ (peak_positive _)))
      (Nat.pow_le_pow_right (by decide) (h i))

def other (j : Nat) :
    Act (fun i : Chunks.High => scale i.val) (fun i => pace i.val.n)
      (fun i => i.val.data) (fun i => encode i.val.n i.val.solve)
      (fun i => allowance j i.val) := by
  let test (i : Chunks.High) := decide (i.val.n ≤ 16)
  have d : Param (fun i : Chunks.High => scale i.val) (fun i => i.val.data)
      (fun i => i.val.n) := ⟨(Fast.id _).fst,dimension (p:=Subtype.val)⟩
  have g : Fast (fun i : Chunks.High => scale i.val) (fun i => i.val.data) test :=
    d.known.le (.nat _ 16)
  apply g.branchAct
  · exact tiny (p:=fun i : {z // test z = true} => i.val.val) j fun i => of_decide_eq_true i.property
  · let Z := {i // test i = false}
    let u (z : Z) := z.val.val
    have a : Big (fun i => scale (u i)) (fun i => (u i).data) u := by
      refine ⟨Fast.id _,dimension,precision,?_⟩
      intro z
      have ht : 16 < z.val.val.n := Nat.lt_of_not_ge (of_decide_eq_false z.property)
      have he := z.val.property
      simp [Chunks.low,ht] at he
      unfold u; omega
    exact a.solve.weaken (fun i => Nat.mul_le_mul_right _ (one ..))

def branch (j : Nat) :
    Act scale (fun x => pace x.n) Input.data
      (fun x => encode x.n x.solve) (allowance j) := by
  have t := (Wide.test 3).weaken (b:=allowance j) (fun x =>
    Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))) (all_scans j x))
  have v : Poly scale Input.n := (Poly.base _).mono fun _ => Nat.le_add_right ..
  apply ((t.keep.act _).rebase v).thenDo
  apply Act.test (cond:=fun x : Input => Chunks.low x.n x.b)
  · exact (shortProgram j Chunks.source (fun i =>
      of_decide_eq_true (Bool.and_eq_true_iff.mp i.property).2)).rebase
      (dimension (p:=fun i : Chunks.Low => i.val))
  · exact other j

def program (j : Nat) :
    Act scale (fun x => pace x.n) Input.raw (fun x => encode x.n x.solve) (allowance j) :=
  (((Wide.scanTables.weaken (all_scans j)).act _).rebase
    ((Poly.base _).mono fun _ => Nat.le_add_right ..)).thenDo (branch j)

end MSSC.Heavy
