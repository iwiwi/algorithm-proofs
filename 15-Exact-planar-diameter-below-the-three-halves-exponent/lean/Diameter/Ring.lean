module

public import Diameter.Visible

@[expose] public section

/-!
# Winners on the exterior in every restriction

An entry dart ends at the indexed apex. Forward steps cost the same
positive amount. No other information about the metric is used here.
-/

namespace Diameter.Polygon

open Planar.QCircuit

def steps (m a b : Nat) := if a ≤ b then b-a else m-a+b

def prev (m b : Nat) := if b = 0 then m-1 else b-1

structure Disk (V D F : Type) where
  A : Layout V D
  face : D → F
  out : F
  G : Graph V
  δ : V → V → Int
  site : Nat → V
  n : Nat
  h : Nat
  f : Nat
  m : Nat
  S : A.Sphere face n h f
  dist : Realizes G δ
  draw : Drawn G A
  L : A.Listing face m
  sites : ∀ i, i < m → L.point i = site i
  inside : ∀ u, u ≠ out → Triangle A face u
  entry : Nat → D
  border : ∀ d, face d = out → ∃ i, i < m ∧ d = entry i
  arc : ∀ i, i < m → face (entry i) = out ∧ A.vertex (entry i) = site (prev m i) ∧
    A.End (entry i) = site i
  E : Int
  pos : 0 < E
  metric : ∀ a b, a < m → b < m → δ (site a) (site b) = E * (steps m a b : Int)

variable {V D F : Type} {s : Set} {a b c d m : Nat}

theorem prev_lt (small : b < m) : prev m b < m := by unfold prev; split <;> omega

theorem steps_add (ha : a < m) (hb : b < m) (ne : a ≠ b) :
    steps m a b = steps m a (prev m b) + 1 := by
  unfold steps prev
  split <;> split <;> split <;> omega

theorem steps_ne (ha : a < m) (hb : b < m) (_hc : c < m) (ne : a ≠ b) :
    steps m a c ≠ steps m b c := by unfold steps; split <;> split <;> omega

theorem before_iff (W : Within m s) (ha : s a) (hb : s b) (ne : a ≠ b) :
    Consecutive s a b ↔ ∀ j, s j → j ≠ a → steps m a (prev m b) < steps m j (prev m b) := by
  have x := W a ha
  have y := W b hb
  constructor
  · rintro ⟨_,_,⟨e,z⟩|⟨e,z⟩⟩ j hj neq <;>
      have := W j hj <;> have := z j hj <;>
      unfold steps prev <;> split <;> split <;> split <;> omega
  intro h
  refine ⟨ha,hb,?_⟩
  rcases Nat.lt_or_gt_of_ne ne with k|k
  · left
    refine ⟨k,fun j hj => ?_⟩
    by_cases eq : j = a
    · omega
    have := W j hj
    have := h j hj eq
    unfold steps prev at this
    split at this <;> split at this <;> split at this <;> omega
  right
  refine ⟨k,fun j hj => ?_⟩
  by_cases eq : j = a
  · omega
  have := W j hj
  have := h j hj eq
  unfold steps prev at this
  split at this <;> split at this <;> split at this <;> omega

namespace Disk
variable (B : Disk V D F)

noncomputable def color (s : Set) := shade B.m B.δ B.site s

theorem selected (S : Live B.m s) (v : V) : s (B.color s v) :=
  (cells B.δ B.site S).selected v

theorem colored (S : Live B.m s) (ha : s a) (hb : b < B.m) :
    B.color s (B.site b) = a ↔
      ∀ j, s j → j ≠ a → steps B.m a b < steps B.m j b := by
  have lt := S.1 a ha
  constructor
  · intro win j hj ne
    have js := S.1 j hj
    have result := (cells B.δ B.site S).beats win hj (Ne.symm ne)
    rw [B.metric a b lt hb,B.metric j b js hb] at result
    have bound : B.E * (steps B.m a b : Int) ≤ B.E * (steps B.m j b : Int) := by
      unfold Ahead at result
      omega
    have := Int.le_of_mul_le_mul_left bound B.pos
    have := steps_ne lt js hb (Ne.symm ne)
    omega
  intro earlier
  apply (cells B.δ B.site S).owns ha
  intro j hj ne
  left
  rw [B.metric a b lt hb,B.metric j b (S.1 j hj) hb]
  apply Int.mul_lt_mul_of_pos_left _ B.pos
  exact Int.ofNat_lt.mpr (earlier j hj (Ne.symm ne))

theorem owns (S : Live B.m s) (ha : s a) : B.color s (B.site a) = a := by
  have := S.1 a ha
  apply (B.colored S ha (S.1 a ha)).mpr
  intro j hj ne
  have := S.1 j hj
  unfold steps
  split <;> split <;> omega

theorem step (S : Live B.m s) (succ : Consecutive s a b) :
    B.color s (B.A.vertex (B.entry b)) = a ∧ B.color s (B.A.End (B.entry b)) = b := by
  have ne : a ≠ b := by obtain ⟨_,_,k⟩ := succ; omega
  have small := S.1 b succ.2.1
  rw [(B.arc b small).2.1,(B.arc b small).2.2]
  exact ⟨(B.colored S succ.1 (prev_lt small)).mpr
    ((before_iff S.1 succ.1 succ.2.1 ne).mp succ),B.owns S succ.2.1⟩

theorem flip (S : Live B.m s) (e : D) (outer : B.face e = B.out)
    (hit : B.color s (B.A.vertex e) ≠ B.color s (B.A.End e)) :
    e = B.entry (B.color s (B.A.End e)) ∧
      Consecutive s (B.color s (B.A.vertex e)) (B.color s (B.A.End e)) := by
  obtain ⟨i,im,rfl⟩ := B.border _ outer
  rw [(B.arc i im).2.1,(B.arc i im).2.2] at hit ⊢
  let k := B.color s (B.site (prev B.m i))
  have sk : s k := B.selected S _
  have best := (B.colored S sk (prev_lt im)).mp rfl
  by_cases si : s i
  · rw [B.owns S si] at hit ⊢
    exact ⟨rfl,(before_iff S.1 sk si hit).mpr best⟩
  apply False.elim
  apply hit
  symm
  apply (B.colored S sk im).mpr
  intro j hj ne
  have one := best j hj ne
  rw [steps_add (S.1 k sk) im (fun eq => si (eq ▸ sk)),
    steps_add (S.1 j hj) im (fun eq => si (eq ▸ hj))]
  omega

end Disk
end Diameter.Polygon
