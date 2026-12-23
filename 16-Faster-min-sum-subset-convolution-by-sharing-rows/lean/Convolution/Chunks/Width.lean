module

public import Convolution.Chunks.Refresh

@[expose] public section
set_option autoImplicit false

/-! A checkpoint and its descendants have short residuals. The stored
offsets themselves can still be long. -/

namespace MSSC.Chunks

def Narrow (x : Input) (i : Nat) (r : Data) (w : Nat) : Prop :=
  (∀ s ∈ cube x.n, (x.leftAt i s - r.a s).natAbs ≤ 2^w ∧
    (x.rightAt i s - r.b s).natAbs ≤ 2^w ∧ (x.state i s - r.c s).natAbs ≤ 2^w) ∧
  ∀ t ∈ r.tags, t.natAbs ≤ 2^w

theorem zero_narrow (x : Input) : Narrow x 0 empty 0 := by
  constructor
  · intro s hs
    simp [Input.leftAt,Input.rightAt,prefixTable,support_on _ hs,Input.state,empty,
      Data.a,Data.b,Data.c,high_zero (x.smallF s),high_zero (x.smallG s)]
  · simp [empty,Data.tags]

theorem save_narrow (x : Input) (u : Data) (i L : Nat) (hp : 0 < L) :
    Narrow x i (save x u i L) (bits L + 2) := by
  have h := bits_pow_bound L
  have hl : 0 < (L:Int) := by omega
  have hv (z : Int) : 0 ≤ z%(L:Int) ∧ z%(L:Int) < (L:Int) :=
    ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ hl⟩
  constructor
  · intro s hs
    have := hv (u.1 s); have := hv (u.2.1 s); have := hv (u.2.2.1 s)
    simp only [Data.a,Data.b,Data.c,save,compress,support_on _ hs,Nat.pow_add,
      show 2^2=4 from rfl]
    omega
  · intro t ht
    obtain ⟨⟨a,c⟩,hc,rfl⟩ := List.mem_map.mp ht
    have hnear := guard_iff.mp (mem_cross.mp hc).2
    have := hv a
    simp only [Nat.pow_add,show 2^2=4 from rfl]
    have : c = -1 ∨ c = 0 ∨ c = 1 := by unfold near at hnear; omega
    rcases this with rfl|rfl|rfl <;> simp only [Int.neg_mul,Int.one_mul,Int.zero_mul] <;> omega

variable {i j w : Nat} {x : Input} {r : Data}

theorem step_bound {a b p : Int} {w d : Nat}
    (h : (a-p*(2:Int)^d).natAbs + 2 ≤ 2^w)
    (e : 2*a ≤ b ∧ b ≤ 2*a+2) : (b-p*(2:Int)^(d+1)).natAbs + 2 ≤ 2^(w+1) := by
  rw [Nat.pow_succ,Int.pow_succ,← Int.mul_assoc]
  omega

theorem growth {f : Nat → Int} {p : Int}
    (h : i ≤ j) (g : (f i-p).natAbs ≤ 2^w)
    (e : ∀ k < j, 2*f k ≤ f (k+1) ∧ f (k+1) ≤ 2*f k+2) :
    (f j-p*(2:Int)^(j-i)).natAbs + 2 ≤ 2^(w+2+(j-i)) := by
  induction j with
  | zero =>
    have := Nat.eq_zero_of_le_zero h; subst i
    simp only [Nat.sub_self,Nat.add_zero,Int.pow_zero,Int.mul_one,Nat.pow_add,show 2^2=4 from rfl]
    have := Nat.two_pow_pos w
    omega
  | succ j ih =>
    by_cases hj : i=j+1
    · subst i
      simp only [Nat.sub_self,Nat.add_zero,Int.pow_zero,Int.mul_one,Nat.pow_add,show 2^2=4 from rfl]
      have := Nat.two_pow_pos w
      omega
    rw [show j+1-i=j-i+1 by omega,← Nat.add_assoc]
    exact step_bound (ih (by omega) fun k hk => e k (by omega)) (e _ (by omega))

theorem Narrow.bounds (hn : Narrow x i r w) (h : i ≤ j) (e : j ≤ x.b+1)
    {s : Mask} (hs : s ∈ cube x.n) :
    (x.leftAt j s - r.a s * (2:Int)^(j-i)).natAbs + 2 ≤ 2^(w+2+(j-i)) ∧
    (x.rightAt j s - r.b s * (2:Int)^(j-i)).natAbs + 2 ≤ 2^(w+2+(j-i)) ∧
    (x.state j s - r.c s * (2:Int)^(j-i)).natAbs + 2 ≤ 2^(w+2+(j-i)) := by
  obtain ⟨hl,hr,hz⟩ := hn.1 _ hs
  refine ⟨growth (f:=fun k => x.leftAt k s) h hl ?_,
    growth (f:=fun k => x.rightAt k s) h hr ?_,
    growth (f:=fun k => x.state k s) h hz (fun _ _ => state_step ..)⟩
  · intro k hk
    have := table_step (b:=x.b) (n:=x.n) (i:=k) (by omega) x.f s
    unfold Input.leftAt; omega
  · intro k hk
    have := table_step (b:=x.b) (n:=x.n) (i:=k) (by omega) x.g s
    unfold Input.rightAt; omega

theorem Narrow.scale (hn : Narrow x i r w) {t : Int} (ht : t ∈ r.tags) (d : Nat) :
    (t*(2:Int)^d).natAbs ≤ 2^(w+2+d) := by
  rw [Int.natAbs_mul,Int.natAbs_pow,Nat.pow_add]
  exact Nat.mul_le_mul_right _ (Nat.le_trans (hn.2 _ ht) (Nat.pow_le_pow_right (by decide) (by omega)))

theorem Narrow.start (hn : Narrow x i r w) (h : i ≤ j) (e : j ≤ x.b+1) :
    Short (atStart x r i j) (w+2+(j-i)) := by
  constructor
  · intro s
    by_cases hs : s ∈ cube x.n
    · have := hn.bounds h e hs
      simp only [Data.a,Data.b,Data.c] at this
      simp only [atStart,load,takeAway,Data.a,Data.b,Data.c,support_on _ hs]
      omega
    · simp [atStart,load,takeAway,Data.a,Data.b,Data.c,support,hs]
  · intro t ht
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
    exact hn.scale hu _

theorem Narrow.step (hn : Narrow x i r w) (h : i ≤ j) (e : j < x.b+1) :
    Short (atStep x r i j) (w+2+(j-i+1)) := by
  constructor
  · intro s
    by_cases hs : s ∈ cube x.n
    · obtain ⟨hl,hr,_⟩ := hn.bounds (j:=j+1) (by omega) e hs
      have hz := step_bound (b:=2*x.state j s) (hn.bounds h (Nat.le_of_lt e) hs).2.2 (by omega)
      rw [show j+1-i=j-i+1 by omega] at hl hr
      rw [Nat.add_assoc (w+2)] at hz
      simp only [Data.a,Data.b,Data.c] at hl hr hz
      simp only [atStep,load,takeAway,threshold,Data.a,Data.b,Data.c,support_on _ hs,Int.add_zero]
      omega
    · simp [atStep,load,takeAway,Data.a,Data.b,Data.c,support,hs]
  · intro t ht
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
    exact hn.scale hu _

end MSSC.Chunks
