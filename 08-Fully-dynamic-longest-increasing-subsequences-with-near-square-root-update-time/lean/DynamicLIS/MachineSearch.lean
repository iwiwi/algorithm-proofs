module

public import DynamicLIS.MeasuredSplit

@[expose] public section

/-! Search a closed interval for its first true predicate, with a sentinel
at the upper endpoint. The caller supplies a proved executable comparison. -/
set_option autoImplicit false
namespace DynamicLIS.Machine

variable {K : Type} [LT K] [DecidableLT K] {W s t u i j k : Nat}
  {self f g c : Code} {x y z : Value K}

theorem Runs.test_yes {P : Prop} [Decidable P] (h : Runs W self f x (.ofBool (decide P)) t)
    (hp : P) (hg : Runs W self g x y u) : Runs W self (.branch f g c) x y (t+u+2) := by
  rw [decide_eq_true hp] at h
  exact h.hit hg

theorem Runs.test_no {P : Prop} [Decidable P] (h : Runs W self f x (.ofBool (decide P)) t)
    (hp : ¬P) (hg : Runs W self g x y u) : Runs W self (.branch f c g) x y (t+u+2) := by
  rw [decide_eq_false hp] at h
  exact h.miss hg

def Code.half (a : Code) := a.thenDo (.op .half)
def Code.mid (a b : Code) := Code.sum a (Code.half (.diff b a))

theorem Runs.half (h : Runs W self f x (.nat i) t) (hw : i≤W) :
    Runs W self f.half x (.nat (i/2)) (t+3) := by
  have he : Op.half.guard W (.nat i : Value K) := by
    simp only [Op.guard,Op.apply,Value.nat,Value.word]; omega
  have h' := h.seq (Runs.atom .half he)
  simpa only [Code.half,Op.apply,Value.nat,show (i : Int) / 2 = (↑(i / 2) : Int) by omega]
    using h'

theorem Runs.mid (hf : Runs W self f x (.nat i) t) (hg : Runs W self g x (.nat j) u)
    (h : i≤j) (hw : j≤W) :
    Runs W self (.mid f g) x (.nat ((i+j)/2)) (2*t+u+15) := by
  have hm := hf.sum ((hg.diff hf h hw).half (by omega)) (by omega)
  rw [show i+(j-i)/2=(i+j)/2 by omega] at hm
  exact hm.weaken (by omega)

def interval (ctx : Value K) (l r : Nat) := Value.pair ctx (.pair (.nat l) (.nat r))

def searchStep (check : Code) :=
  let a := Code.op .left
  let l := (Code.op .right).getL
  let r := (Code.op .right).getR
  let m := Code.mid l r
  Code.branch (.lt l r)
    (.branch (.thenDo (.pair a m) check)
      (.thenDo (.pair a (.pair l m)) .again)
      (.thenDo (.pair a (.pair (.sum m .one) r)) .again)) l

def lowerBound (check : Code) := Code.fix (searchStep check)

def Checks (W : Nat) (check : Code) (ctx : Value K) (l r k t : Nat) :=
  ∀ {i self}, l≤i → i<r →
    Runs W self check (.pair ctx (.nat i)) (.ofBool (decide (k≤i))) t

theorem Checks.step (h : Checks W f x i j k t) (hl : i≤k) (hr : k≤j) (hw : j≤W)
    (hp : 0<W) {d : Nat} (hd : j-i<2^d) :
    Runs W (searchStep f) (searchStep f) (interval x i j) (.nat k) (d*(t+110)+20) := by
  induction d generalizing i j with
  | zero =>
    rw [Nat.pow_zero] at hd
    have h₁ : i=k := by omega
    have h₂ : j=k := by omega
    subst i j
    have hr' : Runs W (searchStep f) (.op .right) (interval x k k)
        (.pair (.nat k) (.nat k)) 1 := .right
    exact ((hr'.getL.lt hr'.getR hp).test_no (by omega) hr'.getL).weaken (by omega)
  | succ d ih =>
    rw [Nat.pow_succ] at hd
    rw [Nat.succ_mul]
    have hr' : Runs W (searchStep f) (.op .right) (interval x i j)
        (.pair (.nat i) (.nat j)) 1 := .right
    have hl' : Runs W (searchStep f) (.op .left) (interval x i j) x 1 := .left
    have cmp := hr'.getL.lt hr'.getR hp
    by_cases hij : i<j
    case neg =>
      have : i=k := by omega
      subst i
      exact (cmp.test_no hij hr'.getL).weaken (by omega)
    have m := hr'.getL.mid hr'.getR (by omega) hw
    have probe := (hl'.pair m).seq (h (i := (i+j)/2) (by omega) (by omega))
    by_cases hc : k≤(i+j)/2
    · have g := ih (i := i) (j := (i+j)/2)
        (fun {_ _} a b => h a (by omega)) hl hc (by omega) (by omega)
      exact (cmp.test_yes hij (probe.test_yes hc
        ((hl'.pair (hr'.getL.pair m)).call g))).weaken (by omega)
    · have g := ih (i := (i+j)/2+1) (j := j)
        (fun {_ _} a b => h (by omega) b) (by omega) hr hw (by omega)
      have m' := m.sum (Runs.one hp) (by omega)
      exact (cmp.test_yes hij (probe.test_no hc
        ((hl'.pair (m'.pair hr'.getR)).call g))).weaken (by omega)

def searchCost (W t : Nat) := logFactor W*(t+110)+21

theorem Checks.search (h : Checks W f x i j k t) (hl : i≤k) (hr : k≤j)
    (hw : j≤W) (hp : 0<W) :
    Runs W self (lowerBound f) (interval x i j) (.nat k) (searchCost W t) := by
  have hd : W+1 < 2^logFactor W := Nat.lt_log2_self
  exact (h.step hl hr hw hp (d := logFactor W) (by omega)).fix

end DynamicLIS.Machine
