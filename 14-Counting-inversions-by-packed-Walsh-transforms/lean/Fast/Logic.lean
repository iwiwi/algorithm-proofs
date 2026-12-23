module

public import Fast.Form

@[expose] public section
namespace Fast.Tab

def ind (p : Prop) [Decidable p] : ℕ := if p then 1 else 0

theorem ind_true {p : Prop} [Decidable p] (h : p) : ind p = 1 := by simp [ind,h]
theorem ind_false {p : Prop} [Decidable p] (h : ¬p) : ind p = 0 := by simp [ind,h]
theorem ind_le (p : Prop) [Decidable p] : ind p ≤ 1 := by unfold ind; split <;> omega

structure Check {X A : Type} (Γ : Scope X A) (p : X → Prop) [DecidablePred p] where
  val : Form Γ (fun x => ind (p x))

variable {X Y A : Type} {Γ : Scope X A} {f g n : X → ℕ} {p q : X → Prop} [DecidablePred p] [DecidablePred q]

def Form.test (h : Form Γ f) (k : Form Γ g) : Check Γ (fun x => f x < g x) := by
  refine ⟨(h.bin k .lt ?_).eq ?_⟩
  · intro x; have := Γ.lower x; rw [Arithmetic.op]; split <;> omega
  intro x
  by_cases e : f x < g x <;> simp [Arithmetic.op,ind,e]

namespace Check

def iff (h : Check Γ p) (e : ∀ x, p x ↔ q x) : Check Γ q :=
  ⟨h.val.eq (fun x => by simp [ind,e x])⟩

def pull (h : Check Γ p) (a : Y → X) : Check (Γ.pull a) (fun y => p (a y)) := ⟨h.val.pull a⟩

def lift (h : Check Γ p) (k : Form Γ n) : Check k.child (fun x => p x.1) := ⟨h.val.lift k⟩

def neg (h : Check Γ p) : Check Γ (fun x => ¬p x) :=
  ⟨((Form.num Γ 1).sub h.val).eq (fun x => by by_cases a : p x <;> simp [ind,a])⟩

def both (h : Check Γ p) (k : Check Γ q) : Check Γ (fun x => p x ∧ q x) :=
  ⟨(h.val.mul k.val (fun x => lt_of_le_of_lt
    (Nat.mul_le_mul (ind_le _) (ind_le _)) (by have := Γ.lower x; omega))).eq
      (fun x => by by_cases a : p x <;> simp [ind,a])⟩

def either (h : Check Γ p) (k : Check Γ q) : Check Γ (fun x => p x ∨ q x) :=
  (h.neg.both k.neg).neg.iff (fun x => by tauto)

def imp (h : Check Γ p) (k : Check Γ q) : Check Γ (fun x => p x → q x) :=
  (h.neg.either k).iff (fun x => by tauto)

end Check

def Form.le (h : Form Γ f) (k : Form Γ g) : Check Γ (fun x => f x ≤ g x) :=
  (k.test h).neg.iff (fun _ => not_lt)

def Form.same (h : Form Γ f) (k : Form Γ g) : Check Γ (fun x => f x = g x) :=
  ((h.le k).both (k.le h)).iff (fun _ => le_antisymm_iff.symm)

def Form.zero (h : Form Γ f) : Check Γ (fun x => f x = 0) := h.same (Form.num Γ 0)

def Form.active (h : Form Γ f) (c : Check Γ p) :
    Form Γ (fun x => ind (p x) * f x) :=
  c.val.mul h (fun x => lt_of_le_of_lt
    (by simpa using Nat.mul_le_mul_right (f x) (ind_le (p x))) (h.lt x))

def Scope.restrict (Γ : Scope X A) (p : X → Prop) := Γ.pull (@Subtype.val X p)

def Form.on (h : Form Γ f) (p : X → Prop) :
    Form (Γ.restrict p) (fun x => f x.val) := h.pull _

/-- Inactive expressions still run. Their total, bounded values are multiplied by zero. -/
def Check.guard (h : Check Γ p) (k : Form (Γ.restrict p) (fun x => f x.val)) :
    Form Γ (fun x => ind (p x)*f x) := by
  let t : Form Γ (fun x => k.term.eval (Γ.width x) (Γ.env x)) := ⟨k.term,fun _ => rfl⟩
  apply (t.active h).eq
  intro x
  by_cases hp : p x
  · exact congrArg (ind (p x) * ·) (k.ok ⟨x,hp⟩)
  rw [ind_false hp,zero_mul,zero_mul]

def Check.guarded (h : Check Γ p) (k : Check (Γ.restrict p) (fun x => q x.val)) :
    Check Γ (fun x => p x ∧ q x) :=
  ⟨(h.guard (f:=fun x => ind (q x)) k.val).eq (fun x => by
    by_cases a : p x <;> simp [ind,a])⟩

def Form.count (h : Form Γ n) {a : Fiber n → Prop} [DecidablePred a] (k : Check h.child a) :
    Form Γ (fun x => ∑ i : Fin (n x), ind (a ⟨x,i⟩)) := by
  apply h.sum k.val
  intro x
  exact lt_of_le_of_lt (Finset.sum_le_sum (fun i _ => ind_le (a ⟨x,i⟩)))
    (by simpa using h.lt x)

def Form.all (h : Form Γ n) {a : Fiber n → Prop} [DecidablePred a] (k : Check h.child a) :
    Check Γ (fun x => ∀ i : Fin (n x), a ⟨x,i⟩) := by
  apply (h.count k.neg).zero.iff
  intro x
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  simp [ind]

def Form.any (h : Form Γ n) {a : Fiber n → Prop} [DecidablePred a] (k : Check h.child a) :
    Check Γ (fun x => ∃ i : Fin (n x), a ⟨x,i⟩) :=
  (h.all k.neg).neg.iff (fun x => by simp)

theorem count_pre (n a : ℕ) (ha : a ≤ n) :
    (∑ i : Fin n, ind (i.val < a)) = a := by
  induction n with
  | zero => simp [show a=0 by omega]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    by_cases h : a ≤ n
    · simp only [Fin.val_castSucc,Fin.val_last,ind_false (Nat.not_lt.mpr h),add_zero,ih h]
    simp only [Fin.val_castSucc, Fin.val_last]
    have z (i : Fin n) : ind (i.val < a) = 1 := ind_true (by omega)
    simp [z,ind_true (show n < a by omega)]
    omega

/-- Count those prefixes with no witness. This selects the first witness
using only bounded sums. -/
def Form.first (h : Form Γ n) {a : Fiber n → Prop} [DecidablePred a] (k : Check h.child a)
    (e : ∀ x, f x < n x) (valid : ∀ x, a ⟨x,⟨f x,e x⟩⟩)
    (least : ∀ x (i : Fin (n x)), a ⟨x,i⟩ → f x ≤ i.val) : Form Γ f := by
  let l := h.lift h
  let ok : Check l.child (fun u => a ⟨u.1.1,u.2⟩) :=
    ⟨⟨k.val.term.rename (Option.map (some : A → Option A)),fun u => by
      rw [Term.renamed]
      have z : l.child.env u ∘ Option.map (some : A → Option A) = h.child.env ⟨u.1.1,u.2⟩ := by
        funext i; cases i <;> rfl
      rw [z]
      exact k.val.ok ⟨u.1.1,u.2⟩⟩⟩
  let b := l.all (ok.imp ((h.idx.lift l).test l.idx))
  apply (h.count b).eq
  intro x
  rw [← count_pre (n x) (f x) (e x).le]
  apply Fintype.sum_congr
  intro i
  unfold ind
  congr 1
  apply propext
  exact ⟨fun he => he ⟨f x,e x⟩ (valid x),fun hi j hj => hi.trans_le (least x j hj)⟩

end Fast.Tab
