module

public import Convolution.Heavy.Active

@[expose] public section
set_option autoImplicit false
set_option cleanup.letToHave false

/-! One shared cache and all the row centers. -/

namespace MSSC.Heavy

theorem anchor_price (q : Digit) (r : Rows) :
    mass (cube q.n) (fun s => anchorCost q (r s) (q.best r s)) ≤ price q r := by
  simp only [anchorCost,mass_add,mass_const,length_cube,mass_mul_right,price,budget,
    volume,Digit.discard]
  rw [Nat.mul_comm q.w]
  have := Nat.mul_le_mul_right q.w (cube_peak q.n)
  omega

namespace Active

variable {A I : Type} [Model A] {n : I → Nat} {x : I → A} {q : I → Digit} {r : I → Rows}

def supplied (h : Active n x q r)
    (hp : Fast n x (poolOf q)) (hc : Fast n x (fun i => (q i).cache)) :
    Act n (speed q) x (fun i => (q i).anchor (r i)) (fee q r) := by
  have a := h.row.anchor (hp.member (masks q)) (hc.member (masks q))
    (fun a => (q a.1).best (r a.1) a.2.val)
  refine h.data.fillVar (f:=fun i s => center (q i).w (r i s) (q i).val blank)
    (t:=fun i s => anchorCost (q i) (r i s) ((q i).best (r i) s))
    h.baseFee (.by_le fun _ => anchor_price ..) ?_ a
  intro i s hs
  have e := Digit.anchor_bound (h.full i) s
  rwa [Digit.anchor,support_on _ hs] at e

def extend {B C D : Type} [Model B] [Model C] [Model D]
    {y : I → B} {z : I → C} {u : I → D} {v b : I → Nat}
    (hp : Work n x y b) (hc : Work n x z b)
    (f : Fast n (fun i => (x i,y i,z i)) y → Fast n (fun i => (x i,y i,z i)) z →
      Act n v (fun i => (x i,y i,z i)) u b) : Act n v x u b := by
  have g := (Fast.id (n:=n) (fun i => (x i,y i,z i))).snd
  exact (hp.both hc).saveAct (f g.fst g.snd)

def centers (h : Active n x q r) :
    Act n (speed q) x (fun i => (q i).anchor (r i)) (fee q r) := by
  exact extend (h.data.pool.code.budget h.baseFee) (h.data.prepare.budget h.baseFee)
    (h.attach (fun i => (poolOf q i,(q i).cache))).supplied

end Active
end MSSC.Heavy
