module
public import Planar.SUniform

@[expose] public section

noncomputable section
namespace Planar.SCPU
open Cell Credit Target
open scoped Classical
variable {D E W : Nat}

namespace Uniform
variable (u : Uniform D E W) (a : Problem D E)

/-- The mathematical witness includes virtual selections and prices. Only data
    is the actual representation passed to the next operation. -/
def invariant (w : Weights a.m) (s : Cell) (b : Nat) :=
  ∃ v : Version W a, v.w = w ∧ v.data = s ∧ lg u.rate a.n * v.credit = b

def account (w : Weights a.m) (l : a.legal w) :
    Account a.g w u.p a.W ((a.n+2)^u.space) (lg u.h a.n*a.z^24)
      (lg u.h a.n*a.z^17) (lg u.h a.n*a.z^15) (lg u.h a.n*a.z^15) where
  inv := u.invariant a
  tapeFits := u.input a w l
  storage := by
    rintro _ _ _ ⟨v,_,rfl,_⟩
    exact u.store a v
  start := by
    obtain ⟨n,p,q⟩ := u.start a w l
    exact ⟨_,_,n,u.bank a (a.first W w l),q,p,a.first W w l,rfl,rfl,rfl⟩
  update := by
    rintro _ _ _ ⟨v,rfl,rfl,rfl⟩ e x g
    let r : Assignment W a := ⟨v,e,x,g⟩
    obtain ⟨n,p,q,h⟩ := u.write a r
    exact ⟨_,_,n,q,h,p,r.next,rfl,rfl,rfl⟩
  read := by
    rintro _ _ _ ⟨v,rfl,rfl,_⟩ x y
    obtain ⟨n,p,q⟩ := u.read a v x y
    exact ⟨_,n,q,p,a.exact v.legal x y⟩

end Uniform

theorem nominal_budget {n : Nat} (two : 2 ≤ n) (h k : Nat) :
    (lg h n*nominal n^k)^23 ≤ n^k*(1*(n.log2+2)^h)^23 := by
  rw [Nat.mul_pow,Nat.one_mul,Nat.mul_comm]
  apply Nat.mul_le_mul_right
  rw [←Nat.pow_mul,Nat.mul_comm,Nat.pow_mul]
  exact Nat.pow_le_pow_left (nominal_down (by omega)) _

theorem poly_budget {n : Nat} (two : 2 ≤ n) (e h : Nat) :
    (n+2)^e ≤ n^(2*e)*(1*(n.log2+2)^h) := by
  rw [Nat.pow_mul,Nat.pow_two]
  have q : n+2 ≤ n*n := by
    have := Nat.mul_le_mul_left n two
    omega
  exact Nat.le_trans (Nat.pow_le_pow_left q _)
    (Nat.le_mul_of_pos_right _ (Nat.mul_pos (by decide) (Nat.pow_pos (by omega))))

/-- Fully dynamic, deterministic, exact, with a fixed program for every pair
    of density and weight exponents. The update guarantee is amortized. -/
theorem online_improvement : improvement := by
  intro D E
  obtain ⟨u⟩ := uniform D E (Nat.le_refl 50)
  refine ⟨u.p,2*u.space,1,u.h,Nat.zero_lt_one,?_⟩
  intro n two
  refine ⟨(n+2)^u.space,lg u.h n*nominal n^24,lg u.h n*nominal n^17,
    lg u.h n*nominal n^15,lg u.h n*nominal n^15,poly_budget two _ _,
    nominal_budget two _ _,nominal_budget two _ _,nominal_budget two _ _,
    nominal_budget two _ _,?_⟩
  intro m k sparse few g valid w legal
  let a : Problem D E := ⟨n,m,k,two,sparse,few,g,valid⟩
  exact ⟨u.account a w legal⟩

end Planar.SCPU
