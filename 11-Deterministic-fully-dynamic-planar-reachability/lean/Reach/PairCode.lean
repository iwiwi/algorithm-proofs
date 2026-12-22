module
public import Reach.ShortLists

@[expose] public section

/-! Polynomial pairing of natural keys. Distinct tags remain disjoint under polynomially many uses with fixed tuple depth. -/
namespace Reach.Alg
open Word
variable {I J K X Y Z : Type} {n c d i j k l x y z t : Nat}
variable {Γ : Env I} {Δ : Env J} {Ω : Env K}
variable [Store X] [Store Y] [Store Z] {f : I → X} {g : I → Y} {r : I → Z}
  {a b m : I → Nat}

def pair (x y : Nat) := (x+y)*(x+y)+y

theorem pair_lower (x y : Nat) : (x+y)*(x+y) ≤ pair x y := Nat.le_add_right ..

theorem pair_upper (x y : Nat) : pair x y < (x+y+1)*(x+y+1) := by
  rw [Nat.succ_mul,Nat.mul_succ]; unfold pair; omega

theorem pair_inj {a b c d : Nat} (h : pair a b = pair c d) : a = c ∧ b = d := by
  have m : ∀ x y u v, pair x y = pair u v → x+y ≤ u+v := by
    intro x y u v e
    apply Nat.le_of_not_lt
    intro l
    have : (u+v+1)*(u+v+1) ≤ (x+y)*(x+y) := Nat.mul_le_mul l l
    have := pair_upper u v
    have := pair_lower x y
    omega
  have e := Nat.le_antisymm (m a b c d h) (m c d a b h.symm)
  unfold pair at h; rw [e] at h; omega

theorem pair_iff {a b c d : Nat} : pair a b = pair c d ↔ a = c ∧ b = d :=
  ⟨pair_inj,by rintro ⟨rfl,rfl⟩;rfl⟩

theorem Quick.code (q : Quick Γ a) (k : Quick Γ b) : Quick Γ (fun i => Alg.pair (a i) (b i)) :=
  ((q.add k).mul (q.add k)).add k

def Fast (f : X → Y) :=
  ∀ {I : Type} {Γ : Env I} {x : I → X}, Quick Γ x → Quick Γ (fun i => f (x i))

def Sparse (f : X → List Y) :=
  ∀ {I : Type} {Γ : Env I} {x : I → X}, Quick Γ x → Few Γ (fun i => f (x i))

theorem Fast.thenDo {u : X → Y} {v : Y → Z} (h : Fast u) (k : Fast v) :
    Fast (fun x => v (u x)) := fun w => k (h w)

theorem Fast.pair {u : X → Y} {v : X → Z} (h : Fast u) (k : Fast v) :
    Fast (fun x => (u x,v x)) := fun w => (h w).pair (k w)

theorem Fast.pre {u : X → Y} {v : Y → List Z} (h : Fast u) (k : Sparse v) :
    Sparse (fun x => v (u x)) := fun w => k (h w)

theorem Sparse.fast {u : X → List Y} (k : Sparse u) : Fast u :=
  fun h => (k h).read

theorem Sparse.length {u : X → List Y} (k : Sparse u) : Fast (fun x => (u x).length) :=
  fun h => (k h).length

theorem single (v : Quick Γ f) : Few Γ (fun i => [f i]) :=
  ⟨v.cons (empty _),tinyConst _ 1⟩

theorem singleton {u : X → Y} (k : Fast u) : Sparse (fun x => [u x]) :=
  fun v => single (k v)

theorem Quick.lt (q : Quick Γ a) (k : Quick Γ b) :
    Quick Γ (fun i => decide (a i < b i)) := q.succ.le k

theorem Quick.min (q : Quick Γ a) (k : Quick Γ b) : Quick Γ (fun i => Nat.min (a i) (b i)) :=
  q.ifLe k q k

theorem Quick.max (q : Quick Γ a) (k : Quick Γ b) : Quick Γ (fun i => Nat.max (a i) (b i)) :=
  q.ifLe k k q

end Reach.Alg
