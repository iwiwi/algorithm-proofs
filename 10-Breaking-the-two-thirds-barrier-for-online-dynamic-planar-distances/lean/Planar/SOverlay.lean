module
public import Planar.SMigration

@[expose] public section

noncomputable section
namespace Planar.SCPU
open Cell QCircuit QCircuit.Layout Credit QPiece
open scoped Classical

/-- The first changed dart suffices. Repeated or unchanged darts in L are harmless. -/
theorem first_discount {V D : Type} {A : Layout V D} {w w' : D → Nat} {δ δ' : V → V → Nat}
    (u : A.Distances w δ) (b : A.Distances w' δ') (h : ∀ e, w e ≤ w' e)
    (L : List D) (same : ∀ e, e ∉ L → w e = w' e)
    (x y : V) (cap : Nat) (enough : δ x y ≤ cap) :
    min (δ' x y) (Minimum.fold cap (fun e => δ' x (A.vertex e) + (w e + δ (A.End e) y)) L)
      = δ x y := by
  apply Nat.le_antisymm
  · apply Nat.le_of_not_gt
    intro q
    let P := fun z => δ' x z + δ z y ≤ δ x y
    have next (e) (s : δ (A.vertex e) y = w e + δ (A.End e) y)
        (r : P (A.vertex e)) : P (A.End e) := by
      unfold P at *
      by_cases l : e ∈ L
      · have k := Minimum.below (fun d => δ' x (A.vertex d) + (w d + δ (A.End d) y)) cap l
        omega
      have p := b.triangle x (A.vertex e) (A.End e)
      have k := b.single e
      rw [same _ l] at s
      omega
    have g : P x := by simp only [P,b.zero,Nat.zero_add,Nat.le_refl]
    have c := (u.path (z:=y) (P:=P) next g).2.1
    unfold P at c
    omega
  · have c := u.increase b h x y
    refine Nat.le_min.mpr ⟨c,Minimum.limit enough ?_⟩
    intro e _
    exact Nat.le_trans (u.triangle x (A.vertex e) y)
      (Nat.add_le_add (u.increase b h _ _) (u.forward e y))

/-- The private metric is carried by a. The current metric uses w. -/
structure Overlay where
  a : District
  w : a.D → Nat
  le : ∀ e, w e ≤ a.d.b.w e
  key : a.D → Nat
  one : ∀ x y, key x = key y → x = y
  L : List a.D
  same : ∀ e, e ∉ L → w e = a.d.b.w e
  few : L.length ≤ a.z^2

namespace Overlay
variable (b : Overlay) (j : b.a.F) (x y : b.a.V) (e : b.a.D) (i : Nat)

def now : Deck := {b.a.d with
  b := {b.a.d.b with w := b.w}
  bd := fun e => Nat.le_trans (b.le e) (b.a.d.bd e)}

abbrev d := b.a.d
abbrev z := b.a.z
abbrev cost := b.now.b.cost
abbrev hi := b.d.b.cost
abbrev weight := b.d.b.c.weight b.w
abbrev tail := b.d.b.p.A.vertex
abbrev tip := b.d.b.p.A.End
abbrev line := (b.a.shore j).line
abbrev n := (b.a.shore j).m
def cap := b.d.ceiling+b.d.ceiling
def score (i : Nat) (e : b.a.D) := if i < b.n j then b.hi ((b.line j).point i) (b.tail e) else 0
def offset (e : b.a.D) := b.weight e + b.cost (b.tip e) y

theorem ordered (e : b.a.D) : b.weight e ≤ b.d.b.c.weight b.d.b.w e :=
  Nat.add_le_add_right (Nat.mul_le_mul_right _ (b.le e)) _

theorem price : b.cost x y ≤ b.d.ceiling := b.now.b.maxPrice _ b.now.bd _ _
theorem enough : b.hi x y ≤ b.d.ceiling := b.d.b.maxPrice _ b.d.bd _ _
theorem dart : b.weight e ≤ b.d.ceiling := by
  have t : 0 < b.d.b.p.h := by
    rw [←b.d.b.p.G.darts.length]
    exact List.length_pos_of_mem (b.d.b.p.G.darts.all e)
  exact Nat.le_trans (b.now.b.maxDart _ b.now.bd e) (Nat.le_mul_of_pos_left _ t)

theorem fits : b.offset y e ≤ b.cap := Nat.add_le_add (b.dart e) (b.price _ _)

def profile : Profile where
  A := b.a.D
  e := b.key
  inj := b.one
  L := b.L
  n := b.n j
  cap := b.cap
  d := b.score j
  bounded i e _ := by
    unfold score;split
    · exact Nat.le_trans (b.enough _ _) (Nat.le_add_right ..)
    exact Nat.zero_le _
  shape x y _ _ := subline (u:=0)
    (b.d.b.model.E.circular b.d.b.model.G (b.line j) (b.tail x) (b.tail y))
    (by intro i h;rwa [Nat.zero_add]) (by intro i h;simp only [score,ite_eq_left h,Nat.zero_add];rfl)

theorem exact_at (h : i < b.n j) :
    min (b.hi ((b.line j).point i) y) ((b.profile j).value (b.offset y) i) =
      b.cost ((b.line j).point i) y := by
  have v := first_discount b.now.b.model.E b.d.b.model.E b.ordered b.L
    (fun e m => congrArg (fun z => z * Code.scale b.d.b.pad b.d.b.cap + b.d.b.c.low e)
      (b.same e m)) ((b.line j).point i) y b.cap
    (Nat.le_trans (b.price _ _) (Nat.le_add_right ..))
  refine Eq.trans (congrArg (min (b.hi ((b.line j).point i) y)) ?_) v
  apply Minimum.substitute
  intro e _
  change b.score j i e + _ = _
  simp only [score,ite_eq_left h];rfl

def site := pair (b.d.into (b.tail e)) (b.now.outOf (b.tip e))
def sites := sparse b.key b.site b.L
def charts := sparse b.d.b.a.v (fun y => (b.profile j).chart (b.offset y)) b.d.b.a.marks
def blocks := b.a.faces.record (fun j => pair (b.profile j).cache (b.charts j))
def data := pair b.sites b.blocks

end Overlay
end Planar.SCPU
