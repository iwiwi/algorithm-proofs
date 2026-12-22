module

public import RangeMode.DeepWindow
public import RangeMode.FamilyResult

@[expose] public section

namespace RangeMode.Gate
open Probe Packed Thin Digits Deep

/-- A menu is an injection of local slots into the global key universe,
equipped with a partial inverse. Values >= d in that inverse mean absent. -/
structure Menu where
  key : Vec
  inv : Vec

structure Good (d U : Nat) (a : Menu) : Prop where
  bound : ∀ k < d, a.key k < U
  left : ∀ k < d, a.inv (a.key k) = k
  right : ∀ k < U, a.inv k < d → a.key (a.inv k) = k

def Menu.restrict (a : Menu) (P : Prefixes) : Prefixes := fun k => P (a.key k)

theorem total_map {d U : Nat} {a : Menu} (h : Good d U a) (Z : VectorI) :
    sumI U (fun x => if a.inv x < d then Z (a.inv x) else 0) = sumI d Z := by
  let v := fun x k => if a.key k = x then Z k else 0
  calc
    _ = sumI U (fun x => sumI d (v x)) := by
      apply sumI_congr
      intro x hx
      by_cases hk : a.inv x < d
      · rw [ite_eq_left hk,← Euclid.sum_single hk (Z (a.inv x))]
        apply sumI_congr
        intro k hk'
        have he : a.inv x = k ↔ a.key k = x := by
          constructor
          · intro e; rw [← e,h.right x hx hk]
          · intro e; rw [← e,h.left _ hk']
        unfold v
        by_cases hm : a.inv x = k
        · rw [ite_eq_left hm,ite_eq_left (he.mp hm),hm]
        · rw [ite_eq_right hm,ite_eq_right (mt he.mpr hm)]
      · have hz : sumI d (v x) = sumI d (fun _ => 0) := by
          apply sumI_congr; intro k hk'
          apply ite_eq_right; intro e
          apply hk; rw [← e,h.left k hk']; exact hk'
        rw [ite_eq_right hk,hz,Euclid.sum_const,Int.mul_zero]
    _ = _ := by
      rw [Euclid.sum_flip]
      exact sumI_congr (fun k hk => Euclid.sum_single (h.bound k hk) _)

structure Plan where
  b : Frame
  H : Bulk.Product
  n : H.n = b.Q
  w : H.w = b.Q
  d : H.d = b.Q
  side : Bool
  charge : Nat

abbrev Menus := Nat → Menu

namespace Plan

def slot (p : Plan) (i j : Nat) := if p.side then j else i
def chosen (p : Plan) (a : Menus) (i j : Nat) := a (p.slot i j)
def Valid (p : Plan) (a : Menus) := ∀ i < p.b.Q, Good p.b.p.D p.b.Q (a i)
abbrev menuTest (p : Plan) (a : Menus) (i g k : Nat) :=
  (a i).inv k < p.b.p.D ∧ (a i).inv k/p.b.E = g

theorem slot_lt {p : Plan} {i j : Nat} (hi : i < p.b.Q) (hj : j < p.b.Q) :
    p.slot i j < p.b.Q := by unfold slot; split <;> assumption

theorem slot_good {p : Plan} {a : Menus} {i j : Nat}
    (h : p.Valid a) (hi : i < p.b.Q) (hj : j < p.b.Q) :
    Good p.b.p.D p.b.Q (p.chosen a i j) := h _ (slot_lt hi hj)

def L (p : Plan) (a : Menus) (P : Prefixes) (m s v : Nat) : Matrix := fun i k =>
  if (p.side = true ∨ p.menuTest a i (p.b.group v) k) ∧
      p.b.active P (p.b.anchor i) k ∧ p.b.fine P i k = p.b.leftV v ∧
      (p.b.quotient P (p.b.anchor i) k%m+s)%m = p.b.label v then 1 else 0

def R (p : Plan) (a : Menus) (P : Prefixes) (m v : Nat) : Matrix := fun j k =>
  if (p.side = false ∨ p.menuTest a j (p.b.group v) k) ∧
      p.b.active P (p.b.anchor j) k ∧ p.b.fine P j k = p.b.rightV v ∧
      p.b.quotient P (p.b.anchor j) k%m = p.b.label v then 1 else 0

end Plan

end RangeMode.Gate
