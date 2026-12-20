module

public import Shellsort.Bellman

/-! Assembly rules for checks made in separate compilations. -/

@[expose] public section
namespace Shellsort.Grid

def Checked (F : Book) (lo hi : Nat) := ∀ t, lo ≤ t → t < hi → PageOk F t

theorem Checked.one {F : Book} {t : Nat} (h : PageOk F t) :
    Checked F t (t+1) := by
  intro j h₁ h₂
  have : j = t := by omega
  exact this.symm ▸ h

theorem Checked.join {F : Book} {lo mi hi : Nat} (h : Checked F lo mi)
    (g : Checked F mi hi) : Checked F lo hi := by
  intro t h₁ h₂
  by_cases ht : t < mi
  · exact h t h₁ ht
  · exact g t (by omega) h₂

structure Certificate (F : Book) : Prop where
  start : score F 0 = 255
  finish : score F (size-1) = 836
  edges : ∀ s < size, ValidAt F s

theorem certificate {F : Book} (h₀ : score F 0 = 255)
    (h₁ : score F (size-1) = 836) (h₂ : Checked F 0 tiles) : Certificate F :=
  ⟨h₀,h₁,all_ok F (fun t ht => h₂ t (Nat.zero_le t) ht)⟩

end Shellsort.Grid
