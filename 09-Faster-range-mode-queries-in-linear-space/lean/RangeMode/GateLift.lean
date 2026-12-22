module

public import RangeMode.GateMap

@[expose] public section

namespace RangeMode.Gate
open Probe Packed Thin Digits Deep

namespace Plan

def localP (p : Plan) (a : Menus) (P : Prefixes) (i j : Nat) :=
  (p.chosen a i j).restrict P

theorem mul_indicator {A B : Prop} [Decidable A] [Decidable B] :
    (if A then 1 else 0 : Int) * (if B then 1 else 0) = if A ∧ B then 1 else 0 := by
  by_cases ha : A <;> by_cases hb : B <;> simp [ha,hb]

theorem available (p : Plan) (a : Menus) (i j g x : Nat) :
    ((p.side = true ∨ p.menuTest a i g x) ∧ (p.side = false ∨ p.menuTest a j g x)) ↔
    p.menuTest a (p.slot i j) g x := by
  cases h : p.side <;> simp [slot,h]

theorem product_at {p : Plan} {a : Menus} {i j x : Nat}
    (h : p.Valid a) (hi : i < p.b.Q) (hj : j < p.b.Q) (hx : x < p.b.Q)
    (P : Prefixes) (m s v : Nat) :
    let c := p.chosen a i j
    let u := p.b.source (c.restrict P)
    p.L a P m s v i x * p.R a P m v j x =
      if c.inv x < p.b.p.D then
        p.b.U u m s v i (c.inv x) * p.b.V u m v j (c.inv x)
      else 0 := by
  intro c u
  rw [L,R,mul_indicator]
  have hv := p.available a i j (p.b.group v) x
  change (_ ∧ _) ↔ c.inv x < _ ∧ c.inv x / _ = _ at hv
  by_cases hh : c.inv x < p.b.p.D
  · rw [ite_eq_left hh]
    have hh' : c.key (c.inv x) = x := (slot_good h hi hj).right x hx hh
    rw [Frame.U,Frame.V,mul_indicator]
    dsimp +instances only [u,Frame.source,Frame.active,Frame.fine,Frame.quotient,Menu.restrict]
    rw [hh']
    split <;> split <;> grind
  · rw [ite_eq_right hh]
    apply ite_eq_right
    grind

theorem product_eq {p : Plan} {a : Menus} {i j : Nat}
    (h : p.Valid a) (hi : i < p.b.Q) (hj : j < p.b.Q) (P : Prefixes) (m s v : Nat) :
    let u := p.b.source (p.localP a P i j)
    entry p.H.d (p.L a P m s v) (p.R a P m v) i j =
      entry p.b.P.d (p.b.U u m s v) (p.b.V u m v) i j := by
  intro u
  rw [entry,dot,entry,dot,p.d,p.b.hd]
  exact (sumI_congr (fun x hx => product_at h hi hj hx P m s v)).trans
    (total_map (slot_good h hi hj) (fun k => p.b.U u m s v i k * p.b.V u m v j k))

end Plan

end RangeMode.Gate
