module

public import Diameter.LeafMetric

@[expose] public section

/-!
# An offer for one normalized profile

The distance through the ports is translation equivariant in the
initial value. The internal alternative uses an absolute distance.
-/

namespace Diameter.Tiny.Data

open Names Meter

variable {V U : Type} [Inhabited V] {G : Graph V} {xs : List (Data V)}
  {δ : V → V → Int} {d : Data V} {x : V} {t R z : Nat}

def part (d : Data V) (s : Sheet U) (tag : Nat) (y : V) (j : Nat) : Meter Int :=
  let r := d.get (d.port j) y
  ⟨s.value tag j+r.out,r.work+9⟩

def through (d : Data V) (s : Sheet U) (tag : Nat) (y : V) :=
  (lowest (d.part s tag y) (List.range d.ports.length)).add (2*d.ports.length+2)

def offer (d : Data V) (s : Sheet U) (tag : Nat) (u : Option V) (initial : Int)
    (bonus : Reward V) (y : V) : Meter Int :=
  let r := d.through s tag y
  match u with
  | none => ⟨bonus.value y r.out,r.work+6⟩
  | some x =>
    let v := d.get x y
    ⟨bonus.value y (min v.out (initial+r.out)),r.work+v.work+9⟩

def maximum (d : Data V) (s : Sheet U) (tag : Nat) (u : Option V)
    (initial : Int) (bonus : Reward V) :=
  highest (d.offer s tag u initial bonus) d.points

def offerFee (z t : Nat) := 2*t+2+(1+(8+12*z+9+2)*t)+(8+12*z)+9
def maximumFee (z t : Nat) := (offerFee z t+1)*z

variable (s : Sheet U) (bonus : Reward V)
  (p : d.points ≠ []) (q : d.ports ≠ []) (size : d.Size z t R)

include p q size in
theorem maximum_work (i : Nat) (u : Option V) (w : Int) :
    (d.maximum s i u w bonus).work ≤ maximumFee z t := by
  refine Nat.le_trans (highest_work (d:=offerFee z t) p ?_) (Nat.mul_le_mul_left _ size.points)
  intro y _
  have c := lowest_work (xs:=List.range d.ports.length) (g:=d.part s i y)
    (by simpa using q) (fun j _ => Nat.add_le_add_right (size.read (d.port j) y) 9)
  rw [List.length_range] at c
  have b := Nat.le_trans c (Nat.add_le_add_left (Nat.mul_le_mul_left _ size.ports) _)
  have l := Nat.mul_le_mul_left 2 size.ports
  cases u with
  | none => dsimp only [offer,through,add_work,offerFee];omega
  | some x =>
    have := size.read x y
    dsimp only [offer,through,add_work,offerFee]
    omega

include q in
theorem via (i : Nat) (y : V) (Z : Int) :
    Z ≤ (d.through s i y).out ↔
      ∀ j, j < d.ports.length → Z ≤ s.value i j+d.value (d.port j) y := by
  have r : List.range d.ports.length ≠ [] := by simpa using q
  simp only [through,add_out,lowest_spec _ _ r,List.mem_range,part,value]

def shift (u : Option V) (b : Int) := if u.isSome then 0 else b

theorem offer_spec (a : World G xs) (metric : Realizes G δ) (m : d ∈ xs)
    {src : U → V} (right : s.Right d.ports.length (d.weight δ src))
    (x : U) (u : Option V) (atX : d.Local (src x) u)
    (y : V) (atY : y ∈ d.points) (Z : Int) :
    let b := s.code x
    Z ≤ bonus.gain (shift u b.initial) + (d.offer s b.tag u b.initial bonus y).out ↔
    Z ≤ bonus.value y (δ (src x) y) := by
  have ports := (a.valid _ m).nonempty _ atY
  let b := s.code x
  have mid (T : Int) : T-b.initial ≤ (d.through s b.tag y).out ↔
      ∀ j, j < d.ports.length → T ≤ δ (src x) (d.port j)+d.value (d.port j) y := by
    rw [via s ports]
    apply forall_congr'
    intro j
    apply forall_congr'
    intro hj
    have e : δ (src x) (d.port j) = b.initial+s.value b.tag j := right.read _ _ hj
    rw [e]
    omega
  have opt (T : Int) : T ≤ δ (src x) y ↔
      d.direct u y T ∧ T-b.initial ≤ (d.through s b.tag y).out := by
    rw [options a metric m atX atY,mid]
  cases u with
  | none =>
    have e : δ (src x) y = b.initial + (d.through s b.tag y).out := by
      have l := opt (δ (src x) y)
      have u := opt (b.initial + (d.through s b.tag y).out)
      simp only [direct,true_and] at l u
      omega
    change Z ≤ bonus.gain b.initial + bonus.value y (d.through s b.tag y).out ↔
      Z ≤ bonus.value y (δ (src x) y)
    rw [e,Reward.add]
  | some t =>
    have e : δ (src x) y = min (d.value t y) (b.initial + (d.through s b.tag y).out) := by
      have l := opt (δ (src x) y)
      have u := opt (min (d.value t y) (b.initial + (d.through s b.tag y).out))
      dsimp only [direct] at l u
      omega
    change Z ≤ bonus.gain 0 + bonus.value y
      (min (d.value t y) (b.initial + (d.through s b.tag y).out)) ↔ Z ≤ bonus.value y (δ (src x) y)
    rw [e,show bonus.gain 0 = 0 by simp [Reward.gain],Int.zero_add]

include p in
theorem maximum_spec (a : World G xs) (metric : Realizes G δ) (m : d ∈ xs)
    {src : U → V} (right : s.Right d.ports.length (d.weight δ src))
    (x : U) (u : Option V) (atX : d.Local (src x) u) (Z : Int) :
    let b := s.code x
    Z ≤ bonus.gain (shift u b.initial) + (d.maximum s b.tag u b.initial bonus).out ↔
      ∃ y ∈ d.points, Z ≤ bonus.value y (δ (src x) y) := by
  let b := s.code x
  have same (y) (h : y ∈ d.points) :
      Z-bonus.gain (shift u b.initial) ≤ (d.offer s b.tag u b.initial bonus y).out ↔
        Z ≤ bonus.value y (δ (src x) y) := by
    refine Iff.trans ?_ (offer_spec s bonus a metric m right x u atX y h Z)
    dsimp only [b]
    omega
  have r := highest_spec (d.offer s b.tag u b.initial bonus) (Z-bonus.gain (shift u b.initial)) p
  rw [show (∃ y ∈ d.points, Z-bonus.gain (shift u b.initial) ≤ (d.offer s b.tag u b.initial bonus y).out) ↔ _
    from exists_congr (fun y => and_congr_right (same y))] at r
  refine Iff.trans ?_ r
  dsimp only [b,maximum]
  omega

end Diameter.Tiny.Data
