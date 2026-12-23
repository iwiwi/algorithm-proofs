module

public import Fast.GAccess

@[expose] public section
namespace Fast.Geo
open Inv Inv.RAM Fast.Tab

def clearBank (b : Bank) : Code := .repeat 1 base (.store b cur 0)
def wipe : ℕ → Code
  | 0 => .skip
  | k+1 => wipe k ▷ clearBank ⟨k%32,Nat.mod_lt _ (by decide)⟩

def Zeroed (n k : ℕ) (m : Heap) :=
  ∀ b : Bank, b.val < k → ∀ i, i < off n → m b i = 0

theorem wipe_add (k : ℕ) : (wipe k).addShift := by
  induction k with
  | zero => exact True.intro
  | succ k ih => exact ⟨ih,room_add,trivial,trivial⟩

variable {n i k : ℕ} {b : Bank} {m v : Heap}

theorem clearBank_run (n : ℕ) (h : Zeroed n k m) (hb : b.val=k) :
    ∃ v, Step n (clearBank b) (init n) m v (800*(n+1)) ∧
      Zeroed n (k+1) v ∧ Saved n m v := by
  have en' : Read n (init n) m base (off n) := es rfl
  obtain ⟨v,hv,hw⟩ := write_vector (b:=b) (d:=0) (r0:=1) (a:=cur) (f:=0)
    (fun _ : Fin (off n) => 0) en' (fun i _ _ _ => by
      simp only [zero_add]
      have hi := i.isLt.trans_le (off_le n)
      exact ⟨ec hi,hi,.zero⟩)
    (c:=800*(n+1)) (by
      change 5+2+2*off n + off n*3 ≤ _
      unfold off; omega)
  refine ⟨v,hv,?_,?_⟩
  · intro c hc j hj
    by_cases e : c=b
    · subst c
      simpa using hw.atIndex ⟨j,hj⟩
    rw [hw.only c e]
    have : c.val ≠ b.val := fun he => e (Fin.ext he)
    exact h c (by omega) _ hj
  intro c j hj
  by_cases e : c=b
  · subst c
    exact hw.kept j (.inr (by omega))
  rw [hw.only c e]

theorem wipe_run (n : ℕ) (m : Heap) {k : ℕ} (hk : k ≤ 32) :
    ∃ v, Step n (wipe k) (init n) m v ((1000*k+1)*(n+1)) ∧
      Zeroed n k v ∧ Saved n m v := by
  induction k with
  | zero =>
    refine ⟨m,Run.skip.more (by simp),?_,fun _ _ _ => rfl⟩
    intro b h; omega
  | succ k ih =>
    obtain ⟨u,hu,zu,su⟩ := ih (by omega)
    obtain ⟨v,hv,zv,sv⟩ := clearBank_run (b:=⟨k%32,Nat.mod_lt _ (by decide)⟩) n zu
      (Nat.mod_eq_of_lt hk)
    exact ⟨v,(hu.seq hv).more (by
      rw [show 1000*(k+1)+1 = (1000*k+1)+1000 by omega, add_mul (1000*k+1)]
      omega),
      zv,su.then sv⟩

def clear := wipe 32
theorem clear_run (n : ℕ) (m : Heap) :
    ∃ v, Step n clear (init n) m v (32001*(n+1)) ∧
      (∀ b i, i < off n → v b i = 0) ∧ Saved n m v := by
  obtain ⟨v,hv,zv,sv⟩ := wipe_run n m (le_refl 32)
  exact ⟨v,hv,fun b => zv b b.isLt,sv⟩

end Fast.Geo
