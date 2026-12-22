module

public import RangeMode.AgSearchCompile

@[expose] public section

namespace RangeMode.AG
open RAM Machine

namespace Monitor

def Poly (d : Nat) (f : Nat → Nat) : Prop := ∃ C, ∀ n, 0<n → f n≤C*n^d

variable {d k : Nat} {f g : Nat → Nat}

theorem Poly.plus (hf : Poly d f) (hg : Poly d g) :
    Poly d (fun n => f n+g n) := by
  obtain ⟨C,hf⟩ := hf
  obtain ⟨D,hg⟩ := hg
  exact ⟨C+D,fun n h => by rw [Nat.add_mul]; exact Nat.add_le_add (hf n h) (hg n h)⟩

theorem Poly.mul (hf : Poly d f) (hg : Poly k g) :
    Poly (d+k) (fun n => f n*g n) := by
  obtain ⟨C,hf⟩ := hf
  obtain ⟨D,hg⟩ := hg
  refine ⟨C*D,fun n h => ?_⟩
  rw [Nat.pow_add]
  exact Nat.le_trans (Nat.mul_le_mul (hf _ h) (hg _ h)) (Nat.le_of_eq (by ac_rfl))

theorem Poly.weaken (hf : Poly d f) (hk : d≤k) :
    Poly k f := by
  obtain ⟨C,hf⟩ := hf
  exact ⟨C,fun _ h => Nat.le_trans (hf _ h) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h hk))⟩

theorem Poly.constant (x : Nat) : Poly d (fun _ => x) :=
  ⟨x,fun _ hn => Nat.le_mul_of_pos_right _ (Nat.pow_pos hn)⟩

theorem Poly.self : Poly 1 (fun n => n) := ⟨1,by simp⟩

theorem Poly.scaled (hf : Poly d f) (c : Nat) :
    Poly d (fun n => c*f n) := (Poly.constant (d:=0) c).mul hf |>.weaken (by omega)

theorem Poly.steps (hf : Poly d f) (hg : Poly k g) :
    Poly (d+k) (fun n => AG.steps (f n) (g n)) :=
  hf.mul (hg.plus (Poly.constant 1))

theorem unit_rate (q : Program) (c : Nat) :
    Poly 4 (Task.unitWork q c) := by
  have hh : Poly 1 kept := Poly.self.scaled 16384
  have hb : Poly 1 parameter := ⟨2,fun _ hn => by rw [Nat.pow_one]; exact param_le hn⟩
  have ht : Poly 1 (fun n => c*parameter n-1) := by
    obtain ⟨C,hc⟩ := hb.scaled c
    exact ⟨C,fun _ hn => Nat.le_trans (Nat.sub_le ..) (hc _ hn)⟩
  have hu := hh.plus (hb.scaled c)
  have hs := (Poly.constant (1+extent q)).plus hu
  have hc := hs.weaken (show 1≤2 by decide) |>.plus ((ht.weaken (by decide)).plus
    (ht.mul (hs.plus (hs.plus hs))))
  have hr := (hs.scaled 2).plus ((hs.scaled 2).plus (Poly.constant 1))
  have hj := (hc.plus (hr.weaken (by decide))).plus
    ((hu.weaken (by decide)).plus (Poly.self.steps Poly.self))
  exact (Poly.self.steps (Poly.self.steps hj)).plus ((hh.steps hh).weaken (by decide))

def bruteTime (n : Nat) := limit n*n^4

theorem charge (q : Program) (c C K : Nat) :
    ∃ D, ∀ n, 0<n → K+7+C*(Task.bill q c n+1)≤D*bruteTime n := by
  obtain ⟨F,hf⟩ := (unit_rate q c).plus (Poly.constant 1)
  obtain ⟨B,hb⟩ := ((((Poly.self.scaled 2).plus (Poly.self.scaled 16384)).plus
    (Poly.constant 1)).weaken (show 1≤4 by decide))
  refine ⟨K+7+C*(F+B),?_⟩
  intro n hn
  have hh : 0<limit n := Nat.pow_pos (Nat.pow_pos (by decide))
  have hq : 0<bruteTime n := Nat.mul_pos hh (Nat.pow_pos hn)
  have ht : Task.bill q c n+1 ≤ (F+B)*bruteTime n := by
    have he := Nat.add_le_add (Nat.mul_le_mul_left (limit n) (hf n hn))
      (Nat.le_trans (hb n hn) (Nat.mul_le_mul_left B (Nat.le_mul_of_pos_left _ hh)))
    rw [Task.bill,kept,bruteTime,Nat.add_mul F,Nat.mul_left_comm F]
    dsimp only at he; omega
  rw [Nat.add_mul,Nat.mul_assoc C]
  exact Nat.add_le_add (Nat.le_mul_of_pos_right _ hq) (Nat.mul_le_mul_left _ ht)

theorem positive (n : Nat) (h : 0<n) : 0<bruteTime n :=
  Nat.mul_pos (Nat.pow_pos (Nat.pow_pos (by decide))) (Nat.pow_pos h)

end Monitor

end RangeMode.AG
