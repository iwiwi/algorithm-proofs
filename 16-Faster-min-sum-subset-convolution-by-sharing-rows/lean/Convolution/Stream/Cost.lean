module

public import Convolution.Stream.Join
public import Convolution.Stream.Powers
public import Convolution.Main

@[expose] public section
set_option autoImplicit false

/-! The work estimate adds over the whole ternary recursion.
The space estimate follows one active path. It charges a complete
retained copy of the flat boundary data at every such level. -/

namespace MSSC.Halves
variable {m b n d e : Nat} {f g : List Int}

def scale (e n b : Nat) := 128*(n+b+2)^3 + 32*(n+b+2)^e

def live (m n : Nat) := rate m+1 + 2^n

/-- Common induction for both leaf schedules. The polynomial factor is
K, the leaf time multiplier is W and the global space multiplier is L. -/
def Solved (p : Schedule) (m d b K W L : Nat) (f g : List Int) : Prop :=
  ∃ h t s, Convolution (m+d) f g h ∧ Stages p m b d f g h t s ∧
    t ≤ (d+1) * (K * (3^d * W)) ∧
    s ≤ (d+1) * (K * L)

variable {K W L : Nat}

theorem whole_large (hw : 2^m ≤ W) (d : Nat) : 2^(m+d) ≤ 3^d * W := by
  rw [Nat.pow_add,Nat.mul_comm]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) hw

theorem scan_le (j b : Nat) : scanCost j b ≤ overhead j b := by
  rw [scanCost,overhead,Nat.mul_assoc _ ((j+2)^2),Nat.pow_succ (j+b+2) 2]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (by omega))

theorem overhead_le {j : Nat} (hj : j ≤ n) (e b : Nat) :
    scanCost j b ≤ scale e n b * 2^j := by
  apply Nat.le_trans (scan_le ..)
  rw [overhead,Nat.mul_right_comm]
  apply Nat.mul_le_mul_right
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    (Nat.le_add_right _ _)

theorem base (hn : m ≤ n) {t : Nat}
    (ht : t ≤ (m+b+2)^e * (rate m+1)) :
    scanCost m b + 32*t ≤ scale e n b * (rate m+1) := by
  apply Nat.le_trans (Nat.add_le_add_right (scan_le ..) (32*t))
  rw [scale,Nat.add_mul,overhead,Nat.mul_right_comm 128 (2^m)]
  apply Nat.add_le_add
  · exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
      (Nat.le_trans (cube_le_rate _) (Nat.le_succ _))
  · rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.le_trans ht
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)))

theorem split_time {a c l : Nat} (hcst : scanCost (m+d+1) b ≤ K * 2^(m+d+1))
    (hw : 2^m ≤ W) (ha : a ≤ (d+1) * (K * (3^d * W)))
    (hc : c ≤ (d+1) * (K * (3^d * W)))
    (hl : l ≤ (d+1) * (K * (3^d * W))) :
    scanCost (m+d+1) b + (a+c+l) ≤ (d+1+1) * (K * (3^(d+1) * W)) := by
  rw [Nat.add_mul (d+1) 1,Nat.one_mul,Nat.add_comm ((d+1)*_)]
  apply Nat.add_le_add
  · exact Nat.le_trans hcst
      (Nat.mul_le_mul_left _ (whole_large hw (d+1)))
  · rw [Nat.pow_succ',Nat.mul_assoc 3,Nat.mul_left_comm K,Nat.mul_left_comm (d+1) 3]
    omega

theorem split_space {a c l : Nat} (hcst : scanCost (m+d+1) b ≤ K * 2^(m+d+1))
    (hlive : 2^(m+d+1) ≤ L)
    (ha : a ≤ (d+1) * (K * L))
    (hc : c ≤ (d+1) * (K * L))
    (hl : l ≤ (d+1) * (K * L)) :
    scanCost (m+d+1) b + max a (max c l) ≤ (d+1+1) * (K * L) := by
  rw [Nat.add_mul (d+1) 1,Nat.one_mul,Nat.add_comm ((d+1)*_)]
  refine Nat.add_le_add ?_ (Nat.max_le.mpr ⟨ha,Nat.max_le.mpr ⟨hc,hl⟩⟩)
  exact Nat.le_trans hcst (Nat.mul_le_mul_left _ hlive)

theorem combine {p : Schedule} (hn : m+d ≤ n)
    (hcst : ∀ j ≤ n, scanCost j b ≤ K * 2^j) (hw : 2^m ≤ W) (hl : 2^n ≤ L)
    (leaf : ∀ u v, BlockFits m b u → BlockFits m b v → Solved p m 0 b K W L u v)
    (hf : BlockFits (m+d) b f) (hg : BlockFits (m+d) b g) :
    Solved p m d b K W L f g := by
  induction d generalizing f g with
  | zero => exact leaf _ _ hf hg
  | succ d ih =>
    have hn' : m+d ≤ n := by omega
    obtain ⟨a,c⟩ := hf.halves
    obtain ⟨u,v⟩ := hg.halves
    obtain ⟨_,_,_,e₀,q₀,t₀,s₀⟩ := ih hn' a u
    obtain ⟨_,_,_,e₁,q₁,t₁,s₁⟩ := ih hn' c u
    obtain ⟨_,_,_,e₂,q₂,t₂,s₂⟩ := ih hn' a v
    have hx := assemble a.1 u.1 e₀ e₁ e₂
    have hy := Stages.split q₀ q₁ q₂
    rw [List.take_append_drop,List.take_append_drop] at hx hy
    have hcap := Nat.le_trans (Nat.pow_le_pow_right (by decide) hn) hl
    exact ⟨_,_,_,hx,hy,split_time (hcst _ hn) hw t₀ t₁ t₂,
      split_space (hcst _ hn) hcap s₀ s₁ s₂⟩

theorem solved :
    ∃ e, ∀ (m n d b : Nat) (f g : List Int), m+d ≤ n →
      BlockFits (m+d) b f → BlockFits (m+d) b g →
      Solved (.localRun algorithm) m d b (scale e n b) (rate m+1) (live m n) f g := by
  obtain ⟨e,he⟩ := algorithm_correct
  refine ⟨e,?_⟩
  intro m n d b f g hn hf hg
  refine combine hn (fun _ h => overhead_le h e b) (Nat.le_succ_of_le (cube_le_rate _))
    (Nat.le_add_left ..) ?_ hf hg
  intro u v hu hv
  obtain ⟨h,t,hc,hw,hs,ht,_⟩ := he m b u v hu.1 hv.1 hu.2 hv.2
  have hbase := base (m:=m) (n:=n) (by omega) (Nat.le_trans (Nat.le_add_right t _) ht)
  refine ⟨h,_,_,hc,.leaf hu hv (hc.fits hu hv) (.localRun (v:=0) hw hs),?_,?_⟩
  · simp only [Nat.pow_zero,Nat.one_mul]
    omega
  · rw [Nat.one_mul]
    exact Nat.le_trans hbase (Nat.mul_le_mul_left _ (Nat.le_add_right ..))

end MSSC.Halves
