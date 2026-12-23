module

public import Fast.Ortho

@[expose] public section
namespace Fast
open Mat

variable {P I D J A F : Type} [Field F]

/-- Walsh on the selected coordinates, identity on the others. -/
def partH [Fintype P] [DecidableEq A] (B : P → Bool) (M : Mat F A A) :=
  tensor (fun i => if B i then M else idm F A)

theorem partH_mul [Fintype P] [DecidableEq P] [Fintype A] [DecidableEq A]
    (B : P → Bool) (M : Mat F A A) :
    partH (fun i => !(B i)) M ⊚ partH B M = power P M := by
  unfold partH power
  rw [tensor_mul]
  congr 1
  funext i
  cases h : B i <;> simp [h]

theorem rate_part [Fintype P] [DecidableEq P] [Fintype A] [DecidableEq A]
    {M : Mat F A A} {c : ℕ} (B : P → Bool) (h : Rate M c) :
    Rate (partH B M) (Fintype.card P*c) := by
  apply Rate.tensor
  intro i
  cases h' : B i
  · exact (Rate.idm F A).more (Nat.zero_le _)
  · exact h

def eraseMain (x : Local D (Axis I)) : Local D (Axis I) := fun d =>
  match d with
  | none => 0
  | some i => x (some i)

def spike (x : Axis I) : Local D (Axis I) := fun d => if d = none then x else 0

theorem erase_decomp (x : Local D (Axis I)) :
    x = eraseMain x + spike (x none) := by
  funext i; cases i <;> simp [eraseMain,spike]

variable [Fintype D] [DecidableEq D]

/-- The selected directions contain no part of the transformed main vector. -/
def Avoid (s : Ortho (Option D)) (B : Option D → Bool) :=
  ∀ i, B i = true → s.e (unitBit none) i = 0

theorem Avoid.active {s : Ortho (Option D)} {B : Option D → Bool} (h : Avoid s B)
    (x : Local D (Axis I)) {i : Option D} (hi : B i = true) :
    s.lift I x i = s.lift I (eraseMain x) i := by
  have hz : s.lift I (spike (D:=D) (x none)) i = 0 := by
    have hp (z : Bits I) (a : I) :
        s.e (fun j => if j = none then z a else 0) i = 0 := by
      have he : (fun j => if j = none then z a else 0) =
          vmul (z a) (unitBit (D:=Option D) none) := by
        ext j; cases j <;> simp [vmul,unitBit]
      rw [he,s.vm,vmul,h i hi,mul_zero]
    ext a <;> simp only [Ortho.lift_apply,spike,Prod.fst_zero,Prod.snd_zero]
    · simpa [apply_ite,ite_apply] using hp (x none).1 a
    · simpa [apply_ite,ite_apply] using hp (x none).2 a
  conv_lhs => rw [erase_decomp x,s.lift_add,Pi.add_apply,hz,add_zero]

theorem Avoid.separate {s : Ortho (Option D)} {B : Option D → Bool} (h : Avoid s B)
    (x y : Local D (Axis I)) (he : ∀ i, B i = false → s.lift I x i = s.lift I y i) :
    x none = y none := by
  have hp (a b : Bits (Option D)) (hab : ∀ i, B i = false → s.e a i = s.e b i) :
      a none = b none := by
    rw [← unit_apply none a,← unit_apply (x:=b) none,← s.iso (unitBit none) a,← s.iso (unitBit none) b]
    apply Fintype.sum_congr
    intro i
    cases hi : B i with
    | false => rw [hab i hi]
    | true => rw [h i hi,zero_mul,zero_mul]
  ext a
  · exact hp (fun i => (x i).1 a) (fun i => (y i).1 a)
      (fun i hi => congrArg (fun z => z.1 a) (he i hi))
  · exact hp (fun i => (x i).2 a) (fun i => (y i).2 a)
      (fun i hi => congrArg (fun z => z.2 a) (he i hi))

variable [Fintype I] [DecidableEq I]

def inside (s : Ortho (Option D)) (B : Option D → Bool) (F I : Type)
    [Field F] [Fintype I] [DecidableEq I] :=
  re (partH B (axisH F I)) (s.lift I) (s.lift I)

theorem Avoid.entry {s : Ortho (Option D)} {B : Option D → Bool} (h : Avoid s B)
    (x y : Local D (Axis I)) :
    inside s B F I x y =
    if x none = y none then inside s B F I (eraseMain x) (eraseMain y) else 0 := by
  by_cases ha : x none = y none
  · rw [ite_eq_left ha]
    unfold inside re partH tensor
    apply Finset.prod_congr rfl
    intro i _
    cases hi : B i with
    | true => rw [h.active x hi,h.active y hi]
    | false =>
      have e : s.lift I y i = s.lift I x i ↔
          s.lift I (eraseMain y) i = s.lift I (eraseMain x) i := by
        conv_lhs => rw [erase_decomp x,erase_decomp y,s.lift_add,s.lift_add,
          Pi.add_apply,Pi.add_apply,ha]
        simp only [add_left_inj]
      simp only [hi,Bool.false_eq_true,ite_false,idm,e]
  rw [ite_eq_right ha]
  have hn : ¬∀ i, B i = false → s.lift I x i = s.lift I y i :=
    fun he => ha (h.separate x y he)
  push Not at hn
  obtain ⟨i,hi,he⟩ := hn
  unfold inside re partH tensor
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi,idm,Ne.symm he])

variable [Fintype J] [DecidableEq J]

def fullEnd (s : Ortho (Option D)) (B : Option D → Bool) (F I J : Type)
    [Field F] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] :
    Mat F (Shape J D (Axis I)) (Shape J D (Axis I)) :=
  fun x y => if x.1 = y.1 then
    inside s B F I ((splitOpt D _).symm (0,x.2)) ((splitOpt D _).symm (0,y.2)) else 0

theorem Avoid.along {s : Ortho (Option D)} {B : Option D → Bool} (h : Avoid s B) (j : J) :
    Fast.along j (inside s B F I) = fullEnd s B F I J := by
  funext x y
  rw [along_apply,h.entry,focus_none,focus_none]
  have e (x : Shape J D (Axis I)) :
      eraseMain (focus j x) = (splitOpt D _).symm (0,x.2) := by
    funext i
    cases i <;> rfl
  rw [e,e,← ite_and]
  simp only [coords_eq,fullEnd]

theorem Avoid.cost {s : Ortho (Option D)} {B : Option D → Bool} (h : Avoid s B)
    [Nonempty J] {c : ℕ} (hc : Rate (axisH F I) c) :
    Rate (fullEnd s B F I J) (Fintype.card (Option D)*c) := by
  obtain ⟨j⟩ := (inferInstance : Nonempty J)
  rw [← h.along j]
  exact rate_along j ((rate_part B hc).re _)

end Fast
