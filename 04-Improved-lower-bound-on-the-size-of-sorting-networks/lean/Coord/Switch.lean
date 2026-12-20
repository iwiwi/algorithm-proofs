module

public import Coord.Draw

/-! # Independent Bernoulli settings and their counterfactual values

A constant setting lets a binary formula be viewed on three slots. The
third setting in that case neither reads nor reserves any physical index.
-/

@[expose] public section
namespace Coordinated
open ButterflyBarrierLB SplitPriceProb SplitPriceCoupling SplinePotential Cells

theorem ble {a b : Bool} : a ≤ b ↔ (a=true → b=true) := by cases a <;> cases b <;> decide
theorem ib_le {a b : Bool} (h : a ≤ b) : indBool a ≤ indBool b := ib_imp.mpr (ble.mp h)

def pole (o b : Bool) : Atom :=
  if sign o b then ⟨46699999999999999999999,by decide⟩ else ⟨0,by decide⟩

theorem pole_mono (o : Bool) {a b : Bool} (h : a ≤ b) :
    orient o (pole o a) (pole o b) ≤ orient o (pole o b) (pole o a) := by
  cases o <;> cases a <;> cases b <;> revert h <;> decide +kernel

inductive Switch (S : Nat) where
  | fixed (b : Bool)
  | site (i : Fin S)
  deriving DecidableEq

namespace Switch
variable {S : Nat} {o : Bool} {c : Scope S} {μ : Law S}
variable {a b : Switch S} {x y : World S}

def test (c : Scope S) (i : Fin S) (x : Atom) := thresh ((c.bits i).getD 0) x

def bit (c : Scope S) (o : Bool) : Switch S → Obs S
  | .fixed b => fun _ => b
  | .site i => fun x => sign o (test c i (x i))

def bias (c : Scope S) (o : Bool) : Switch S → Rat
  | .fixed b => indBool b
  | .site i =>
    let p := (((c.bits i).getD 0 : Nat) : Rat)/(card : Rat)
    if o then 1-p else p

def touch : Switch S → List (Fin S)
  | .fixed _ => []
  | .site i => [i]

def disjoint (a b : Switch S) := ∀ i, i ∈ a.touch → i ∉ b.touch

def legal (c : Scope S) : Switch S → Prop
  | .fixed _ => True
  | .site i => i.val < c.size ∧ ∃ k, c.bits i = some k ∧ 0 < k ∧ k < card

def uniform (μ : Law S) (a : Switch S) : Prop := ∀ i ∈ a.touch, μ i = unifLaw

def dual : Switch S → Switch S
  | .fixed b => .fixed (!b)
  | .site i => .site i

def write (o : Bool) (x : World S) (v : Bool) : Switch S → World S
  | .fixed _ => x
  | .site i => setCoord x i (pole o v)

theorem disjoint.symm (h : a.disjoint b) : b.disjoint a := fun i hi hj => h i hj hi

theorem legal.next (h : a.legal c) : a.legal c.next := by
  cases a with
  | fixed => trivial
  | site i => exact ⟨Nat.lt_succ_of_lt h.1,h.2⟩

theorem bit_next (c : Scope S) (o : Bool) (a : Switch S) : a.bit c.next o = a.bit c o := by
  cases a <;> rfl

theorem bias_next (c : Scope S) (o : Bool) (a : Switch S) : a.bias c.next o = a.bias c o := by
  cases a <;> rfl

theorem bit_dual (c : Scope S) (o : Bool) (a : Switch S) :
    a.dual.bit c (!o) = fun w => !a.bit c o w := by
  cases a <;> funext w <;> simp [dual,bit,sign_not]

theorem bias_dual (c : Scope S) (o : Bool) (a : Switch S) : a.dual.bias c (!o) = 1-a.bias c o := by
  cases a with
  | fixed v => exact ib_flip v
  | site i => cases o <;> simp only [dual,bias,Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte] <;> grind

@[simp] theorem touch_dual (a : Switch S) : a.dual.touch = a.touch := by cases a <;> rfl

theorem legal.dual (ha : a.legal c) : a.dual.legal c := by cases a <;> exact ha

theorem legal.good (h : a.legal c) (o : Bool) : Good c o (a.bit c o) := by
  cases a with
  | fixed v => exact Good.const ..
  | site i =>
    obtain ⟨hi,k,hk,_,_⟩ := h
    refine ⟨?_,?_⟩
    · intro x y he
      have ht := he i hi
      simp only [bit,test,hk,Option.getD_some] at ht ⊢
      rw [ht]
    · intro x y hu
      have he := hu i
      cases o
      · exact ib_imp.mp (thresh_mono _ he)
      · have hm := ib_imp.mp (thresh_mono ((c.bits i).getD 0) (x:=y i) (y:=x i) he)
        simp only [bit,sign,test,↓reduceIte]; grind

theorem write_good (a : Switch S) (o : Bool) (v : Bool) (he : c.agree x y) :
    c.agree (a.write o x v) (a.write o y v) := by
  cases a with
  | fixed => exact he
  | site => exact he.write _ _

theorem write_up (a : Switch S) {u v : Bool} (he : up o x y) (hv : u ≤ v) :
    up o (a.write o x u) (a.write o y v) := by
  cases a with
  | fixed => exact he
  | site i =>
    intro j
    by_cases h : j=i
    · subst j; simp only [write,setCoord,↓reduceIte]; exact pole_mono o hv
    · simp only [write,setCoord,h,↓reduceIte]; exact he j

theorem test_pole {i : Fin S} (h : (site i).legal c) (o v : Bool) :
    sign o (test c i (pole o v)) = v := by
  obtain ⟨_,k,hk,h0,h1⟩ := h
  unfold card at h1
  cases o <;> cases v <;> simp [test,hk,pole,sign,thresh] <;> omega

theorem write_current (ha : a.legal c) (o : Bool) (x : World S) :
    c.agree (a.write o x (a.bit c o x)) x := by
  cases a with
  | fixed => exact fun j => c.sees_same _ _
  | site i =>
    intro j; by_cases hj : j=i
    · subst j
      have h := congrArg (sign o) (test_pole ha o ((site i).bit c o x))
      rw [sign_sign] at h
      obtain ⟨_,k,hk,_⟩ := ha
      intro _
      simpa only [write,setCoord,↓reduceIte,hk,bit,test,Option.getD_some,sign_sign] using h
    · simp only [write,setCoord,hj,↓reduceIte]; exact c.sees_same _ _

def untouched {α : Type} (a : Switch S) (F : World S → α) :=
  ∀ i ∈ a.touch, ∀ x v, F (setCoord x i v) = F x

theorem disjoint.read (h : a.disjoint b) (c : Scope S) (o : Bool) : a.untouched (b.bit c o) := by
  intro i hi x v
  have hn := h i hi
  cases b with
  | fixed => rfl
  | site j =>
    have hji : j ≠ i := by intro hj; subst hj; exact hn (List.mem_singleton_self _)
    simp [bit,setCoord,hji]

theorem write_kills (a : Switch S) (o : Bool) (v : Bool) :
    a.untouched (fun x => a.write o x v) := by
  intro i hi x w; cases a with
  | fixed => cases hi
  | site j => rw [List.mem_singleton.mp hi]; exact set_twice _ _ _ _

theorem write_comm (h : a.disjoint b) (o : Bool) (x : World S) (u v : Bool) :
    a.write o (b.write o x v) u = b.write o (a.write o x u) v := by
  cases a with
  | fixed => rfl
  | site i => cases b with
    | fixed => rfl
    | site j =>
      have hji : j ≠ i := by intro hj; subst j; exact h i (List.mem_singleton_self _) (List.mem_singleton_self _)
      exact set_comm x hji _ _

theorem legal.bit_mass (h : a.legal c) (o : Bool) (hμ : IsLaw μ) (hu : a.uniform μ) :
    P μ (a.bit c o) = a.bias c o := by
  cases a with
  | fixed v => exact P_const hμ v
  | site i =>
    obtain ⟨_,k,hk,_,hlt⟩ := h
    have e : P μ (fun x => test c i (x i)) = (k : Rat) / (card : Rat) := by
      unfold P
      rw [expProd_marginal_coord μ hμ i (fun x => indBool (test c i x)),hu i (List.mem_singleton_self _)]
      simp only [test,hk,Option.getD_some]
      exact unifLaw_thresh (Nat.le_of_lt hlt)
    cases o
    · simp only [bit,sign,Bool.false_eq_true,↓reduceIte,bias,hk,Option.getD_some]; exact e
    · simp only [bit,sign,↓reduceIte,bias,hk,Option.getD_some]; rw [P_not hμ,e]

theorem legal.factor (h : a.legal c) (o : Bool) (hμ : IsLaw μ) (hu : a.uniform μ)
    (F : Amount S) (hf : a.untouched F) :
    E μ (fun x => indBool (a.bit c o x) * F x) = a.bias c o * E μ F := by
  rw [←h.bit_mass o hμ hu]
  cases a with
  | fixed v => rw [bit,P_const hμ]; exact expProd_mul_left _ _ _
  | site i =>
    let φ := fun v => indBool (sign o (test c i v))
    exact (expProd_coord_indep μ hμ i φ F (hf i (List.mem_singleton_self _))).trans
      (congrArg (· * E μ F) (expProd_marginal_coord μ hμ i φ).symm)

end Switch

def mix (p l h : Rat) : Rat := (1-p)*l+p*h

theorem mix_bit (v : Bool) (l h : Rat) :
    (if v then h else l) = l + indBool v * (h-l) := by
  cases v <;> simp [indBool] <;> grind

theorem Switch.legal.sample {S : Nat} {c : Scope S} {μ : Law S} {a : Switch S}
    (h : a.legal c) (o : Bool) (hμ : IsLaw μ) (hu : a.uniform μ)
    (F : Bool → Amount S) (hf : ∀ b, a.untouched (F b)) :
    E μ (fun x => F (a.bit c o x) x) =
    E μ (fun x => mix (a.bias c o) (F false x) (F true x)) := by
  have he : ∀ x, F (a.bit c o x) x = F false x +
      indBool (a.bit c o x) * (F true x - F false x) := by
    intro x; rw [←mix_bit]; cases a.bit c o x <;> rfl
  have hf2 := h.factor o hμ hu (fun x => F true x - F false x)
    (fun i hi x v => by simp only [hf true i hi,hf false i hi])
  unfold E at hf2 ⊢
  rw [expProd_congr μ _ _ he,expProd_add, hf2]
  simp only [mix,expProd_sub,expProd_add,expProd_mul_left]
  grind

theorem Scope.agree.trans {S : Nat} {c : Scope S} {x y z : World S}
    (h : c.agree x y) (g : c.agree y z) : c.agree x z := by
  intro i hi
  have a := h i hi
  have b := g i hi
  cases hh : c.bits i <;> rw [hh] at a b <;> exact a.trans b

end Coordinated
