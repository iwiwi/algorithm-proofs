module

public import Coord.Reduction
public import Coord.Joint

/-!
# Signals on an ordered product space

The polarity false uses the original order. The polarity true reverses
every coordinate, and an actual wire is then read in complementary bits.
A Bernoulli coordinate is observable only through one fixed test.
Fresh coordinates give access to every atom when released.
-/

@[expose] public section
namespace Coordinated
open ButterflyBarrierLB SplitPriceProb SplitPriceCoupling SplinePotential Cells

abbrev Amount (S : Nat) := World S → Rat
abbrev IsLaw {S : Nat} (μ : Law S) := ∀ i, IsProb (μ i)
abbrev E {S : Nat} (μ : Law S) (f : Amount S) := expProd μ f
abbrev P {S : Nat} (μ : Law S) (f : Obs S) := expProd μ (fun ω => indBool (f ω))
def nominal (S : Nat) : Law S := fun _ => unifLaw

theorem nominal_ok {S : Nat} : IsLaw (nominal S) := fun _ => unifLaw_isProb

variable {S : Nat}

def orient {α : Type} (o : Bool) (x y : α) : α := if o then y else x
def sign (o a : Bool) : Bool := if o then !a else a
def inDir (o : Bool) (f : Obs S) : Obs S := fun x => sign o (f x)
def up (o : Bool) (x y : World S) : Prop := ∀ i, orient o (x i) (y i) ≤ orient o (y i) (x i)

theorem sign_sign (o a : Bool) : sign o (sign o a) = a := by cases o <;> cases a <;> rfl
theorem sign_not (o a : Bool) : sign (!o) a = !(sign o a) := by cases o <;> cases a <;> rfl
theorem up_flip {o : Bool} {x y : World S} (hu : up o x y) : up (!o) y x := by
  cases o <;> exact hu

theorem ib_range (a : Bool) : unit (indBool a) := by cases a <;> unfold unit <;> decide
theorem ib_flip (a : Bool) : indBool (!a) = 1 - indBool a := by cases a <;> decide +kernel
theorem ib_and (a b : Bool) : indBool (a && b) = indBool a * indBool b := by
  cases a <;> cases b <;> decide +kernel
theorem ib_or (a b : Bool) : indBool (a || b) = indBool a + indBool b - indBool (a && b) := by
  cases a <;> cases b <;> decide +kernel
theorem ib_imp {a b : Bool} : indBool a ≤ indBool b ↔ (a=true → b=true) := by
  cases a <;> cases b <;> decide +kernel

structure Scope (S : Nat) where
  bits : Fin S → Option Nat
  size : Nat

def Scope.sees (c : Scope S) (i : Fin S) (a b : Atom) : Prop :=
  i.val < c.size → match c.bits i with
  | .none => a=b
  | .some m => thresh m a = thresh m b

def Scope.agree (c : Scope S) (x y : World S) : Prop := ∀ i, c.sees i (x i) (y i)

def Scope.next (c : Scope S) : Scope S := ⟨c.bits,c.size+1⟩

def Scope.fresh (c : Scope S) (i : Fin S) : Prop := i.val=c.size ∧ c.bits i = none

def Seen (c : Scope S) {α : Type} (f : World S → α) : Prop :=
  ∀ x y, c.agree x y → f x = f y

def Rising (o : Bool) (f : Obs S) : Prop :=
  ∀ x y, up o x y → f x=true → f y=true

structure Good (c : Scope S) (o : Bool) (f : Obs S) : Prop where
  visible : Seen c f
  rising : Rising o f

structure Level (c : Scope S) (o : Bool) (u : Amount S) : Prop where
  visible : Seen c u
  rising : ∀ x y, up o x y → u x ≤ u y
  range : ∀ x, unit (u x)

variable {c : Scope S} {o : Bool} {i : Fin S} {f g : Obs S} {x y : World S}

theorem Scope.sees_same (c : Scope S) (i : Fin S) (a : Atom) : c.sees i a a := by
  intro _; split <;> rfl

theorem Scope.agree.write (h : c.agree x y) (i : Fin S) (a : Atom) :
    c.agree (setCoord x i a) (setCoord y i a) := by
  intro j; by_cases hj : j=i
  · subst hj; simp only [setCoord,↓reduceIte]; exact c.sees_same _ _
  · simp only [setCoord,hj,↓reduceIte]; exact h j

theorem up.write (h : up o x y) (i : Fin S) (a : Atom) :
    up o (setCoord x i a) (setCoord y i a) := by
  intro j; by_cases hj : j=i
  · subst hj; simp only [setCoord,↓reduceIte]; exact Fin.le_refl _
  · simp only [setCoord,hj,↓reduceIte]; exact h j

theorem Scope.agree.back (h : c.next.agree x y) : c.agree x y :=
  fun j hj => h j (Nat.lt_succ_of_lt hj)

theorem Scope.fresh.read (h : c.fresh i) (hxy : c.next.agree x y) : x i = y i := by
  have hh := hxy i (show i.val < c.size+1 by have := h.1; omega)
  simpa only [Scope.next,h.2] using hh

theorem Seen.next {α : Type} {F : World S → α} (h : Seen c F) : Seen c.next F :=
  fun _ _ hxy => h _ _ hxy.back

theorem Seen.free {α : Type} {F : World S → α} (h : Seen c F) (hi : c.size ≤ i.val)
    (x : World S) (a : Atom) : F (setCoord x i a) = F x := by
  apply h; intro j; by_cases hj : j=i
  · subst hj; exact fun hh => False.elim ((Nat.not_lt_of_ge hi) hh)
  · simp only [setCoord,hj,↓reduceIte]; exact c.sees_same _ _

theorem Good.next (hf : Good c o f) : Good c.next o f := ⟨hf.visible.next,hf.rising⟩

theorem Good.neg (hf : Good c o f) : Good c (!o) (fun x => !f x) :=
  ⟨fun x y h => by rw [hf.visible x y h], fun x y h h1 => by
    have h2 : up o y x := by simpa only [Bool.not_not] using up_flip h
    have h3 := hf.rising y x h2
    simp only [Bool.not_eq_true'] at *
    cases ha : f x <;> cases hb : f y <;> grind⟩

theorem Good.phys (hf : Good c o f) : Good c false (inDir o f) := by
  cases o
  · exact hf
  · exact hf.neg

theorem Good.present (hf : Good c false f) (o : Bool) : Good c o (inDir o f) := by
  cases o
  · exact hf
  · exact hf.neg

theorem Good.ind (hf : Good c o f) : Level c o (fun x => indBool (f x)) :=
  ⟨fun x y h => by rw [hf.visible x y h],fun x y h => ib_imp.mpr (hf.rising _ _ h), fun _ => ib_range _⟩

theorem Good.and (hf : Good c o f) (hg : Good c o g) : Good c o (fun x => f x && g x) := by
  refine ⟨fun x y h => by rw [hf.visible _ _ h,hg.visible _ _ h],?_⟩
  intro x y h he; simp only [Bool.and_eq_true] at he ⊢
  exact ⟨hf.rising x y h he.1,hg.rising x y h he.2⟩

theorem Good.or (hf : Good c o f) (hg : Good c o g) : Good c o (fun x => f x || g x) := by
  refine ⟨fun x y h => by rw [hf.visible _ _ h,hg.visible _ _ h],?_⟩
  intro x y h he; simp only [Bool.or_eq_true] at he ⊢
  exact Or.imp (hf.rising x y h) (hg.rising x y h) he

theorem Good.const (c : Scope S) (o a : Bool) : Good c o (fun _ => a) :=
  ⟨fun _ _ _ => rfl,fun _ _ _ h => h⟩

theorem Level.const (c : Scope S) (o : Bool) {a : Rat} (ha : unit a) : Level c o (fun _ => a) :=
  ⟨fun _ _ _ => rfl,fun _ _ _ => Rat.le_refl,fun _ => ha⟩

theorem Rise_FKG {f g : Obs S} {μ : Law S} (hm : IsLaw μ)
    (hf : Rising false f) (hg : Rising false g) :
    P μ f * P μ g ≤ P μ (fun x => f x && g x) := by
  have h := expProd_fkg μ hm (fun x => indBool (f x)) (fun x => indBool (g x))
    (fun x y h => ib_imp.mpr (hf x y h)) (fun x y h => ib_imp.mpr (hg x y h))
  simpa only [P,ib_and] using h

theorem P_unit {μ : Law S} (hm : IsLaw μ) (f : Obs S) : unit (P μ f) :=
  expProd_indBool_bounds hm f

theorem P_const {μ : Law S} (hm : IsLaw μ) (a : Bool) :
    P μ (fun _ => a) = indBool a := expProd_const μ hm _

theorem P_not {μ : Law S} (hm : IsLaw μ) (f : Obs S) :
    P μ (fun x => !f x) = 1-P μ f := by
  simp only [P,ib_flip,expProd_sub,expProd_const μ hm]

theorem P_le {μ : Law S} (hm : IsLaw μ) (h : ∀ x, f x=true → g x=true) : P μ f ≤ P μ g :=
  expProd_mono μ (fun i => (hm i).1) _ _ fun x => ib_imp.mpr (h x)

theorem P_or (μ : Law S) (f g : Obs S) :
    P μ (fun x => f x || g x) = P μ f + P μ g - P μ (fun x => f x && g x) := by
  simp only [P,ib_or,expProd_sub,expProd_add]

theorem Joint.of_good {μ : Law S} (hm : IsLaw μ) (hf : Good c o f) (hg : Good c o g) :
    Joint (P μ f) (P μ g) (P μ (fun x => f x && g x)) := by
  refine ⟨?_,P_le hm (fun x hx => (Bool.and_eq_true _ _ |>.mp hx).1),
             P_le hm (fun x hx => (Bool.and_eq_true _ _ |>.mp hx).2)⟩
  cases o
  · exact Rise_FKG hm hf.rising hg.rising
  · have h := Rise_FKG hm hf.neg.rising hg.neg.rising
    have he : (fun x => (!f x) && (!g x)) = (fun x => !(f x || g x)) := by
      funext x; simp
    rw [he,P_not hm,P_not hm,P_not hm,P_or] at h
    grind

end Coordinated
