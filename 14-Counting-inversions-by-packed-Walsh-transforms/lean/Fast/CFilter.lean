module

public import Fast.CEncoded

@[expose] public section
namespace Fast.Cascade
open Mat

variable {F X R W : Type} [Field F] [Fintype X] [DecidableEq X]
  {E U M N A B : Mat F X X} {s : X → F}

theorem other [Fintype F] (h : U ⊚ E = idm F X) : E ⊚ U = idm F X := by
  apply mat_ext
  intro x
  have hi : Function.Injective (act E) := by
    intro x y e
    have he := congrArg (act U) e
    simpa only [← act_mul,h,act_id] using he
  obtain ⟨y,rfl⟩ := Finite.surjective_of_injective hi x
  rw [act_mul,← act_mul U,h,act_id,act_id]

theorem dual [Fintype F] (h : U ⊚ E = idm F X)
    (ha : E ⊚ A = diag s ⊚ E) : A ⊚ U = U ⊚ diag s := by
  calc
    A ⊚ U = U ⊚ (E ⊚ A) ⊚ U := by rw [← mul_assoc',h,id_mul]
    _ = U ⊚ diag s := by rw [ha,← mul_assoc',mul_assoc' _ E,other h,mul_id]

omit [DecidableEq X] in
def freq (E U M : Mat F X X) := E ⊚ M ⊚ U

theorem un_freq (h : U ⊚ E = idm F X) (A : Mat F X X) :
    U ⊚ freq E U A ⊚ E = A := by
  rw [freq,← mul_assoc',← mul_assoc',h,id_mul,mul_assoc',h,mul_id]

theorem freq_left (ha : E ⊚ A = diag s ⊚ E) (M : Mat F X X) (i j : X) :
    freq E U (A ⊚ M) i j = s i * freq E U M i j := by
  rw [freq,← mul_assoc',ha,mul_assoc',mul_assoc' (diag s),diag_mul]
  simp only [freq,mul_assoc']

theorem freq_right [Fintype F] (h : U ⊚ E = idm F X)
    (ha : E ⊚ A = diag s ⊚ E) (M : Mat F X X) (i j : X) :
    freq E U (M ⊚ A) i j = freq E U M i j * s j := by
  rw [freq,mul_assoc',mul_assoc' M,dual h ha,← mul_assoc',← mul_assoc' _ _ (diag s),
      mul_diag]
  simp only [freq,mul_assoc']

omit [DecidableEq X] in
theorem freq_mix (E U M N : Mat F X X) (a b : F) (i j : X) :
    freq E U (fun k l => a*M k l+b*N k l) i j =
      a*freq E U M i j + b*freq E U N i j := by
  have e : E ⊚ (fun k l => a*M k l+b*N k l) =
      fun k l => a*(E ⊚ M) k l+b*(E ⊚ N) k l := by
    funext k l
    simp only [mul,mul_add,Finset.mul_sum,Finset.sum_add_distrib]
    congr 1 <;> exact Fintype.sum_congr _ _ fun _ => by ring
  rw [freq,e]
  simp only [freq,mul,add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum]

variable [Fintype R] [Fintype W] {T : Mat F R W} {b c n : ℕ}

/-- Evaluate a polynomial of the commutator without paying for either
spectral conversion. The degree will be bounded by an absolute constant. -/
theorem filter_cost [Fintype F] (h : U ⊚ E = idm F X)
    (ha : E ⊚ A = diag s ⊚ E) (hh : Encoded T A b) (hc : Encoded T M c)
    {f : F → F} (hp : Horner f n) :
    ∃ N, Encoded T N (8^(n+1)*(b+c+2)) ∧
      ∀ i j, freq E U N i j = f (s i-s j) * freq E U M i j := by
  induction hp with
  | nil =>
    refine ⟨_,(hc.mix hc 0 0).more (by norm_num; omega),?_⟩
    intro i j
    rw [freq_mix]
    simp
  | @step f n a d hf ih =>
    obtain ⟨N,hn,he⟩ := ih
    have hz := (((hn.mul hh).mix (hh.mul hn) 1 (-1)).mix (hn.mix hc (-a) d) 1 1)
    refine ⟨_,hz.more ?_,?_⟩
    · have hu : 1*(b+c+2) ≤ 8^(n+1)*(b+c+2) :=
        Nat.mul_le_mul_right _ (Nat.one_le_pow _ _ (by decide))
      rw [pow_succ _ (n+1),mul_right_comm _ 8]
      omega
    intro i j
    rw [freq_mix,freq_mix,freq_mix,freq_left ha,freq_right h ha,he]
    ring

end Fast.Cascade
