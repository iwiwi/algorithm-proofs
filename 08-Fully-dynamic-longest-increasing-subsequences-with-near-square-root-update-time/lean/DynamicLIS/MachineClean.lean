module

public import DynamicLIS.MachineOps

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace DynamicLIS.Machine

variable {K : Type} {x y z : Value K} {p q r : Ref K}
  {i j k n m W t u : Nat} {self a b c : Code}
  {h g : Heap K} {s s' s'' : State K} {l : List (Cont K)} {rom : List Code}

def Sized (W n : Nat) : Ref K → Prop
  | .num x => x.natAbs≤W
  | .key _ => True
  | .ptr i => i<n

theorem Sized.mono (hp : Sized W n p) (hn : n≤m) : Sized W m p := by
  cases p with
  | num | key => exact hp
  | ptr _ => exact Nat.lt_of_lt_of_le hp hn

def Clean (W : Nat) (h : Heap K) :=
  ∀ i,i<h.used → Sized W h.used (h.read i).1 ∧ Sized W h.used (h.read i).2

theorem Clean.push (hc : Clean W h) (hp : Sized W h.used p) (hq : Sized W h.used q) :
    Clean W (h.push p q) := by
  intro i hi
  rw [Heap.push] at hi
  simp only [Heap.push] at hi ⊢
  split
  · exact ⟨hp.mono (Nat.le_succ _),hq.mono (Nat.le_succ _)⟩
  · rename_i hn
    obtain ⟨a,b⟩ := hc i (by omega)
    exact ⟨a.mono (Nat.le_succ _),b.mono (Nat.le_succ _)⟩

theorem At.sized (ha : At h p x) (hx : Fits W x) : Sized W h.used p := by
  cases ha with
  | num | key => exact hx
  | pair hi => exact hi

theorem At.fits (ha : At h p x) (hh : Clean W h) (hp : Sized W h.used p) : Fits W x := by
  induction ha with
  | num | key => exact hp
  | @pair i p q a b hi he _ _ ih ij =>
    have hs := hh i hi
    rw [he] at hs
    exact ⟨ih hs.1,ij hs.2⟩

theorem At.fields (ha : At h p (.pair x y)) :
    ∃ i r s,p=.ptr i ∧ i<h.used ∧ h.read i=(r,s) ∧ At h r x ∧ At h s y := by
  cases ha with
  | pair hi he ha hb => exact ⟨_,_,_,rfl,hi,he,ha,hb⟩

theorem At.num_eq {d : Int} (ha : At h p (.num d)) : p=.num d := by cases ha;rfl

theorem At.key_eq {B : K} (ha : At h p (.key B)) : p=.key B := by cases ha;rfl

theorem At.nat_eq (ha : At h p (.nat i)) : p=.num i := ha.num_eq

theorem Sized.nat (hi : i≤W) : Sized W n (.num i : Ref K) := by
  simpa [Sized] using hi

def Heap.clear (h : Heap K) := {h with used:=0}

theorem Heap.clear_clean (h : Heap K) (W : Nat) : Clean W h.clear :=
  fun _ hi => False.elim (Nat.not_lt_zero _ hi)

end DynamicLIS.Machine
