module

public import Diameter.SourceStep

@[expose] public section

/-!
# Ordered multi-source recursion

The resource induction pays for both endpoints, every contracted arc,
the surviving input at each child, and even linear copying of the left
child's output list. A query uses one contraction record per level.
-/

namespace Diameter.Multiple

open Planar.QCircuit PathOrder Climb

variable {V D F : Type} {A : Layout V D} {face : D → F}
  {w : D → Int} {order ord : D → Nat} {P : Paths A w order} {I : Instance V D}
  {n h f m l r i j k b : Nat} {L : A.Listing face m} {K : V → Nat}
  {T : Table V D}

noncomputable def units (S : A.Sphere face n h f) (P : Paths A w order)
    (L : A.Listing face m) (b l r : Nat) (I : Instance V D) :=
  2*(r-l)+1 + I.arcs.length + b*(2*budget S P L l r)

theorem units_min (S : A.Sphere face n h f) (P : Paths A w order) (L : A.Listing face m)
    (b l r : Nat) (I : Instance V D) : I.arcs.length+1 ≤ units S P L b l r I := by
  unfold units
  omega

theorem units_max (S : A.Sphere face n h f) (P : Paths A w order) (L : A.Listing face m)
    (b l : Nat) (top : r < m) (I : Instance V D) :
    units S P L b l r I ≤ 2*m+I.arcs.length+b*(4*h) := by
  have := Nat.mul_le_mul_left b (show 2*budget S P L l r ≤ 4*h by
    have := budget_cap S P L l r; omega)
  unfold units
  omega

theorem units_split (S : A.Sphere face n h f) (P : Paths A w order) (L : A.Listing face m)
    (I : Instance V D) {J : Instance V D} (lj : l ≤ j) (jr : j < r) (rm : r < m)
    (cap : J.arcs.length ≤ budget S P L l r) (b : Nat) :
    I.arcs.length+1+units S P L b l j J+units S P L b (j+1) r J ≤
    units S P L (b+1) l r I := by
  have e := Nat.mul_le_mul_left b (Nat.mul_le_mul_left 2 (budget_split S P L lj jr rm))
  rw [Nat.mul_add,Nat.mul_add] at e
  unfold units
  rw [Nat.succ_mul b]
  omega

variable [DecidableEq D] [Inhabited V] [Inhabited D]

def assemble (K : V → Nat) (order ord : D → Nat) (source : Nat → V) (k : Nat) :
    Nat → Nat → Nat → Instance V D → Meter (Index V D)
  | 0, l, _, I => (finish K order source k l I).add 1
  | b+1, l, r, I =>
    if r ≤ l then (finish K order source k l I).add 1 else
      let j := (l+r)/2
      let z := pass K order ord source k l r I
      let a := assemble K order ord source k b l j z.out.next
      let c := assemble K order ord source k b (j+1) r z.out.next
      (join K z.out.table l j r z.out.rows a.out c.out).add
        (z.work+a.work+c.work+3)

def Success (S : A.Sphere face n h f) (P : Paths A w order) (L : A.Listing face m)
    (k b l r : Nat) (I : Instance V D) (z : Meter (Index V D)) :=
  Right P L I l r k b z.out ∧ z.out.changes.length ≤ units S P L b l r I ∧
  z.work ≤ (fee k+b)*units S P L b l r I

omit [DecidableEq D] in
theorem alone (S : A.Sphere face n h f) (key : Keys K k)
    (p : Interval P L k I l l) (b : Nat) :
    Success S P L k b l l I ((finish K order L.point k l I).add 1) := by
  obtain ⟨ok,u,w⟩ := finish_spec key p b
  have bound := units_min S P L b l l I
  exact ⟨ok,by rw [Meter.add_out]; omega,by
    rw [Meter.add_work,Nat.add_comm 1]
    exact Nat.le_trans w (Nat.mul_le_mul (by omega) bound)⟩

theorem assemble_spec (S : A.Sphere face n h f) (ω : Numbered A ord)
    (key : Keys K k) (p : Interval P L k I l r) (height : r-l < 2^b) :
    Success S P L k b l r I (assemble K order ord L.point k b l r I) := by
  induction b generalizing l r I with
  | zero =>
    rw [Nat.pow_zero] at height
    have := p.le
    have e : r = l := by omega
    subst r
    exact alone S key p 0
  | succ b ih =>
    rw [assemble]
    split
    next endHere =>
      have e := Nat.le_antisymm endHere p.le
      subst r
      exact alone S key p _
    next more =>
      rw [Nat.pow_succ] at height
      have lt : l < r := by omega
      let j := (l+r)/2
      have lj : l ≤ j := by unfold j; omega
      have jr : j < r := by unfold j; omega
      let z := pass K order ord L.point k l r I
      let a := assemble K order ord L.point k b l j z.out.next
      let c := assemble K order ord L.point k b (j+1) r z.out.next
      obtain ⟨ok,size,w⟩ := pass_spec S ω key p lt
      have low : Interval P L k z.out.next l j :=
        descend S ω p lt ok (Nat.le_refl _) lj (Nat.le_of_lt jr)
      have high : Interval P L k z.out.next (j+1) r :=
        descend S ω p lt ok (by omega) jr (Nat.le_refl _)
      obtain ⟨one,left,wl⟩ := ih low (by unfold j; omega)
      obtain ⟨two,right,wr⟩ := ih high (by unfold j; omega)
      have potential := units_split S P L I lj jr p.top
        (J:=z.out.next) (budget_positive S (p.both lt) ω ok) b
      have rate := Nat.mul_le_mul_left (fee k+b) potential
      rw [Nat.mul_add,Nat.mul_add,Nat.add_mul (fee k) b (I.arcs.length+1)] at rate
      change z.out.rows.length ≤ I.arcs.length at size
      change z.work+2*z.out.rows.length+6 ≤ fee k*(I.arcs.length+1) at w
      change a.out.changes.length ≤ _ at left
      change c.out.changes.length ≤ _ at right
      change a.work ≤ _ at wl
      change c.work ≤ _ at wr
      refine ⟨join_spec S (p.both lt) key ok lj jr one two,?_,?_⟩
      · change (emit l r z.out.rows ++ (a.out.changes++c.out.changes)).length ≤ _
        rw [List.length_append,List.length_append,emit,List.length_map]
        omega
      change z.work+a.work+c.work+3+(2*z.out.rows.length+a.out.changes.length+3) ≤ _
      rw [←Nat.add_assoc (fee k) b 1,Nat.succ_mul (fee k+b)]
      omega

end Diameter.Multiple
