module

public import RangeMode.AgCardData

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Band (Strip)

theorem large_limit (a : Band.Params) : patternCount a*a.G≤a.Q := by
  rw [Nat.mul_comm,←a.GQ,a.M_eq]
  exact Nat.mul_le_mul_left _ (Nat.le_trans (pattern_count a) (a.power (by decide)))

theorem large_split {a : Band.Params} {u : Nat}
    (hi : u<patternCount a*a.G) :
    u/a.G/a.zone.types<a.screen.delay ∧ u%a.G<a.G := by
  have ht := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_right
    (Nat.lt_of_le_of_lt (Nat.zero_le _) hi))
  exact ⟨(Nat.div_lt_iff_lt_mul ht).mpr ((Nat.div_lt_iff_lt_mul a.gp).mpr hi),Nat.mod_lt _ a.gp⟩

variable {I J : Type} {e : Env I} {g : Env J} {f : J → I}
  {a : I → Band.Params} {A : I → List Nat} {j k : I → Nat}
  {hi : ∀ i, j i<(a i).u}

structure StripPlan (e : Env I) (a : I → Band.Params) (A : I → List Nat)
    (j : I → Nat) (hi : ∀ i, j i<(a i).u) : Prop
    extends IndexedGrid e a A (fun i => Geometry.strip (a i) (j i) (hi i)) where
  levelNo : Know e j

theorem StripPlan.pull (h : StripPlan e a A j hi) (hf : Refines e g f) :
    StripPlan g (fun i => a (f i)) (fun i => A (f i))
      (fun i => j (f i)) (fun _ => hi _) :=
  ⟨h.toIndexedGrid.pull hf,h.levelNo.pull hf⟩

theorem StripPlan.cards (h : StripPlan e a A j hi) (left r : Bool)
    (hk : Know e k) (hu : ∀ i, k i<patternCount (a i)*(a i).G) :
    CardData e a (fun i => ((a i).strip (j i) (hi i)).cards
      ((a i).common.P (A i)) left r (k i)) := by
  have hv := hk.mod h.G
  have hr := hk.div h.G
  have hl i := large_split (hu i)
  have hm := (h.side r).scan (hr.div h.kinds) (fun i => (hl i).1)
    hv (fun i => (hl i).2) (hr.mod h.kinds)
  exact h.card left hv (fun i => (hl i).2) (Survey.choose h.toRefs r hv (fun i => (hl i).2) hm)

theorem StripPlan.filter (h : StripPlan e a A j hi) (left : Bool) (hk : Know e k)
    (hu : ∀ i, k i<(a i).cuts (j i)*2) :
    CardData e a (fun i => ((a i).strip (j i) (hi i)).filter
      ((a i).common.P (A i)) left (k i)) := by
  have hl i := Nat.le_of_lt (hi i)
  have hx := hk.div h.room.two
  have hv i := (Nat.div_lt_iff_lt_mul (by decide : 0<2)).mpr (hu i)
  have hs i : (k i/2)*(a i).stride (j i)<(a i).Q := by
    rw [←(a i).cut_eq (hl i)]
    exact Nat.mul_lt_mul_of_pos_right (hv i) (Nat.pow_pos (by decide))
  have hr := hx.mul (h.stride h.levelNo) (h.nat (fun i => Nat.le_trans
    (Nat.le_of_lt (hs i)) (a i).QN))
  apply h.card left (h.anchor hr) (fun i => anchor_valid (hs i))
  constructor
  intro J g f b hf hb _
  have p := h.pull hf
  have hp := p.rangePositive p.levelNo (fun _ => hl _)
    ((hx.sub (hk.mod h.room.two)).pull hf)
    (fun i => by have := hv (f i); omega) hb
  exact ((Flag.lt p.room hb p.kD).and hp).atTime _

end RangeMode.AG
