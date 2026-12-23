module

public import Fast.VFields

@[expose] public section
namespace Fast.Vec
open Inv Inv.RAM Fast.Tab

namespace Encode
variable {X A : Type} {Γ : Scope X A} {q : X → Slice}
  {i p x z n t : X → ℕ} (v : View Γ q)

def base (v : View Γ q) : Form Γ (fun y => baseC (q y)) := by
  let l := v.L.div (Form.num Γ 4) (fun _ => by decide)
  have h (y : X) : 3*((q y).L / 4) < Γ.width y :=
    v.bits (by have := (q y).L_le_W; omega)
  exact ((Form.num Γ 3).mul l (fun y => (h y).trans Nat.lt_two_pow_self)).pow h

def upper (w : Form Γ z) (l : Form Γ n) (k : Form Γ t) (hl : ∀ y, n y ≤ (q y).M) :
    Form Γ (fun y => countGt (q y).h (z y) (n y) (t y)) :=
  l.count ((k.lift l).test ((v.lift l).tagAt (w.lift l) l.idx
    (fun y => y.2.isLt.trans_le (hl y.1))))

def applyOne (u : Form Γ x) (a : Form Γ p) (w : Form Γ z)
    (l : Form Γ n) (k : Form Γ t) (hu : ∀ y, x y < (q y).R)
    (hl : ∀ y, n y < (q y).M) (hk : ∀ y, t y < (q y).s) :
    Form Γ (fun y => bump (q y) (x y) (p y) (z y) (n y) (t y)) := by
  let c := base v
  let g := v.recordAt a k (fun y => (hk y).trans_le (row_room _))
  let f := upper v w l k (fun y => (hl y).le)
  let d := (u.div c (fun _ => base_pos _)).mul c (fun y =>
    (Nat.div_mul_le_self _ _).trans_lt (u.lt y))
  let e := u.add g (fun y => by
    rw [v.cap]
    exact (Nat.le_add_right _ 0).trans_lt
      (field_sum (hu y).le (get_lt _ _ _).le (Nat.zero_le _)))
  let h := e.add f (fun y => by
    rw [v.cap]
    exact field_sum (hu y).le (get_lt _ _ _).le ((gt_bound _ _ _ _).trans (hl y).le))
  exact d.add (h.rem c (fun _ => base_pos _)) (fun y => by
    rw [v.cap]
    exact (bump_bound (hu y) _ _ _ _).trans (q y).R_lt)

def change (r : Form Γ i) (u : Form Γ x) (w : Form Γ z) (a : Form Γ p)
    (hi : ∀ y, i y < (q y).s) :
    Form Γ (fun y => changeRow (q y) (i y) (x y) (z y) (p y)) := by
  let l := v.B
  let m := v.lift l
  let off := r.mul l (fun y => by
    rw [v.cap]
    exact (q y).elt_lt (Nat.mul_le_mul_right _ (hi y).le))
  let j := (off.lift l).add l.idx (fun y => by
    rw [m.cap]
    exact (q y.1).elt_lt (field_slot (hi y.1) y.2.isLt).le)
  let k := m.tagAt (w.lift l) j (fun y => field_slot (hi y.1) y.2.isLt)
  let f := m.recordAt (u.lift l) l.idx (fun y => y.2.isLt)
  let b := applyOne m f (a.lift l) (w.lift l) j k (fun _ => get_lt _ _ _)
    (fun y => field_slot (hi y.1) y.2.isLt) (fun _ => get_lt _ _ _)
  exact l.joined v.L b (fun y => v.bits (by rw [← (q y).Wrow]; omega))
    (fun _ => bump_bound (get_lt _ _ _) _ _ _ _)

def step (a : Form Γ p) (w : Form Γ z) :
    Form Γ (fun y => advance (q y) (p y) (z y)) := by
  let l := v.s
  let m := v.lift l
  let g := m.recordAt (a.lift l) l.idx (fun y => y.2.isLt.trans_le (row_room _))
  let f := upper m (w.lift l) m.M l.idx (fun _ => le_rfl)
  let h := g.add f (fun y => by
    rw [m.cap]
    exact (Nat.le_add_left _ 0).trans_lt (by
      rw [← add_assoc]
      exact field_sum (Nat.zero_le _) (get_lt _ _ _).le (gt_bound _ _ _ _)))
  exact l.joined v.L (h.rem (base m) (fun _ => base_pos _))
    (fun y => v.bits (by have := lane_space (q y); omega)) (fun _ => lane_fit _ _)

end Encode

def replaceRow : Recipe rowIndex (fun t => changeRow t.q.toSlice t.x t.y t.z t.w) :=
  Encode.change (modulus _).v (arg1 _) (arg2 _) (arg3 _) (arg4 _) (fun t => t.property)

def replaceCarry : Recipe full (fun t => advance t.q.toSlice t.x t.y) :=
  Encode.step (modulus _).v (arg1 _) (arg2 _)

end Fast.Vec
