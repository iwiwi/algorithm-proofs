module

public import RangeMode.RunInterp
public import RangeMode.Digits

@[expose] public section

/-! Tensor powers of the small interpolation rule. Digits of the
*sum* need not be normalized. The final weight receives the actual
integer sum, so carries are handled without any assumptions. -/
namespace RangeMode.Run.Roots
open Euclid Digits

theorem plus (n m : Nat) (f : VectorI) :
    sumI (n+m) f = sumI n f + sumI m (fun j => f (n+j)) := by
  induction m with
  | zero => simp [sumI]
  | succ m ih => rw [← Nat.add_assoc,sumI,ih,sumI,Int.add_assoc]

theorem flatten (n m : Nat) (f : VectorI) :
    sumI (n*m) f = sumI n (fun i => sumI m (fun j => f (pair m i j))) := by
  induction n with
  | zero => simp [sumI]
  | succ n ih => rw [Nat.succ_mul,plus,ih,sumI]; rfl

theorem exchange (n m : Nat) (x y a b : VectorI) (f : Matrix) :
    sumI n (fun i => sumI m (fun j => (x i*a j)*(y i*b j)*f i j)) =
    sumI m (fun j => a j*b j * sumI n (fun i => x i*y i*f i j)) := by
  rw [sum_flip]
  apply sumI_congr; intro j _
  rw [← sum_scale]
  apply sumI_congr; intro i _
  ac_rfl

def r (b : Nat) := 2*b-1
def rank (b d : Nat) := (r b + 1)^d

def evalAt (b : Nat) : Nat → Nat → Nat → Int
  | 0,_,_ => 1
  | d+1,t,x => point ((t/rank b d)*(x%b)) * evalAt b d (t%rank b d) (x/b)

def output (b : Nat) : Nat → Nat → VectorI → Int
  | 0,_,f => f 0
  | d+1,t,f => transform (r b) (t/rank b d) fun s =>
      output b d (t%rank b d) (fun j => f (s+b*j))

def scale (b : Nat) : Nat → Int
  | 0 => 1
  | d+1 => prod (r b) (r b) * scale b d

theorem scale_ne (b d : Nat) : scale b d ≠ 0 := by
  induction d with
  | zero => simp [scale]
  | succ d ih => exact Int.mul_ne_zero (prod_ne _ _) ih

theorem split (b d x y : Nat) (f : VectorI) :
    sumI (rank b (d+1)) (fun t => evalAt b (d+1) t x * evalAt b (d+1) t y * output b (d+1) t f) =
    sumI (rank b d) (fun j => evalAt b d j (x/b) * evalAt b d j (y/b) *
      sumI (r b+1) (fun i => point (i*(x%b)) * point (i*(y%b)) *
        transform (r b) i (fun s => output b d j (fun u => f (s+b*u))))) := by
  let g := fun i j => transform (r b) i (fun s => output b d j (fun u => f (s+b*u)))
  rw [show rank b (d+1) = (r b+1)*rank b d from Nat.pow_succ',flatten]
  apply Eq.trans _ (exchange (r b+1) (rank b d) (fun i => point (i*(x%b)))
    (fun i => point (i*(y%b))) (fun j => evalAt b d j (x/b)) (fun j => evalAt b d j (y/b)) g)
  apply sumI_congr; intro i _
  apply sumI_congr; intro j hj
  rw [evalAt,evalAt,output,pair_fst hj,pair_snd hj]

theorem rejoin (x y b : Nat) :
    x%b+y%b+b*(x/b+y/b) = x+y := by
  rw [Nat.mul_add]
  have := Nat.div_add_mod x b
  have := Nat.div_add_mod y b
  omega

theorem tensor {b d x y : Nat} (hb : 0 < b) (hx : x < b^d) (hy : y < b^d)
    (f : VectorI) :
    sumI (rank b d) (fun t => evalAt b d t x * evalAt b d t y * output b d t f) =
    scale b d * f (x+y) := by
  induction d generalizing x y f with
  | zero =>
    rw [Nat.pow_zero] at hx hy
    simp [rank,sumI,evalAt,scale,output,show x = 0 by omega,show y = 0 by omega]
  | succ d ih =>
    rw [Nat.pow_succ] at hx hy
    have h1 : x%b+y%b < r b := by
      have := Nat.mod_lt x hb
      have := Nat.mod_lt y hb
      unfold r; omega
    rw [split,scale]
    simp only [interpolate h1]
    let g : VectorI := fun u => f (x%b+y%b+b*u)
    have h2 := ih ((Nat.div_lt_iff_lt_mul hb).mpr hx) ((Nat.div_lt_iff_lt_mul hb).mpr hy) g
    rw [Int.mul_assoc,← rejoin x y b,show f (x%b+y%b+b*(x/b+y/b)) = g (x/b+y/b) from rfl,
      ← h2,← sum_scale]
    apply sumI_congr; intro t _
    exact Int.mul_left_comm _ _ _

end RangeMode.Run.Roots
