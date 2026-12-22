module
public import Reach.PathRepair

@[expose] public section

/-! A two-level static directory grouped by rank, without uniform key distributions or hashing. -/
namespace Reach.Snapshot
open Packed Wagner _root_.Reach.Sep Paths Rotation Model Cost
variable {n : Nat} {G D : Graph n} {x y : Fin n}
variable {H F : List (Op n)} {o : Op n} {L U K W : List (Key n)}

variable {e f : Key n} {i j : Nat}

def value (e : Key n) := n*e.1.val + e.2.val

theorem value_inj (h : value e = value f) : e=f := by
  have a := unstripe (i:=e.1.val) e.2.isLt
  have b := unstripe (i:=f.1.val) f.2.isLt
  unfold value at h
  rw [h] at a
  exact Prod.ext (Fin.ext (a.1.symm.trans b.1)) (Fin.ext (a.2.symm.trans b.2))

def earlier (L : List (Key n)) (e : Key n) :=
  fun f => f ∈ L ∧ value f < value e

noncomputable def ord (L : List (Key n)) (e : Key n) := size (earlier L e)

theorem ord_mono (L : List (Key n)) (h : value e ≤ value f) : ord L e ≤ ord L f :=
  size_mono fun _ t => ⟨t.1,Nat.lt_of_lt_of_le t.2 h⟩

theorem ord_strict (m : e ∈ L) (h : value e < value f) : ord L e < ord L f :=
  size_lt (fun _ t => ⟨t.1,Nat.lt_trans t.2 h⟩) ⟨e,⟨m,h⟩,fun t => Nat.lt_irrefl _ t.2⟩

theorem ord_inj (m : e ∈ L) (t : f ∈ L) (h : ord L e = ord L f) : e=f := by
  apply value_inj
  apply Nat.le_antisymm
  · exact Nat.le_of_not_gt fun r => (Nat.ne_of_lt (ord_strict t r)) h.symm
  exact Nat.le_of_not_gt fun r => (Nat.ne_of_lt (ord_strict m r)) h

def bins (n : Nat) := 7 * radius n

noncomputable def bin (L : List (Key n)) (e : Key n) := ord L e / radius n

def stored (L : List (Key n)) (i : Nat) (e : Key n) := e ∈ L ∧ bin L e = i

theorem bin_bound (l : L.Nodup) (q : L.length ≤ 7*n) (m : e ∈ L) :
    bin L e < bins n := by
  have t : ord L e < size (fun z => z ∈ L) :=
    size_lt (fun _ b => b.1) ⟨_,m,fun b => Nat.lt_irrefl _ b.2⟩
  have r : Lists (fun z => z ∈ L) L := ⟨l,fun _ => Iff.rfl⟩
  rw [r.size_eq] at t
  apply (Nat.div_lt_iff_lt_mul (radius_pos _)).mpr
  rw [bins,Nat.mul_assoc,←Nat.pow_two]
  have := (square n).1; omega

theorem bin_size (L : List (Key n)) (i : Nat) : size (stored L i) ≤ radius n := by
  let f := fun e => (⟨ord L e % radius n,Nat.mod_lt _ (radius_pos _)⟩ : Fin (radius n))
  have t : size (stored L i) ≤ size (fun _ : Fin (radius n) => True) := by
    apply charge_once (fun v e => f e=v)
    · exact fun e _ => ⟨f e,trivial,rfl⟩
    intro x _ e g b c m z
    have h : ord L e % radius n = ord L g % radius n :=
      congrArg Fin.val (m.trans z.symm)
    have r : ord L e / radius n = ord L g / radius n := b.2.trans c.2.symm
    have a := Nat.div_add_mod (ord L e) (radius n)
    rw [h,r,Nat.div_add_mod] at a
    exact ord_inj b.1 c.1 a.symm
  exact Nat.le_trans t (ceiling _)

theorem stored_order (b : stored L j f) (l : value f ≤ value e) :
    j ≤ bin L e := by
  rw [←b.2]; exact Nat.div_le_div_right (ord_mono _ l)

end Reach.Snapshot
