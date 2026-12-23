module

public import Diameter.Bands.Walks
public import Diameter.Signed.Driver

@[expose] public section

/-!
# Materializing new arc lengths, preserving absent directions
-/

namespace Diameter.Instance

open Bands Planar.QCircuit

variable {n h f : Nat} (g : Instance n h f) {ss : Scales} (l : g.Banded ss)

def narrowCost (n : Nat) (ss : Scales) (x : Int) : Meter Int :=
  if x = (absent n : Int) then ⟨x,2⟩ else (encode ss x).add 2

def rebuild (ss : Scales) : Meter (Instance n h f) :=
  let t := Slots.store (Index.fin h) (fun d => narrowCost n ss (g.cost d))
  ⟨⟨g.map,g.face,Slots.atKey (Index.fin h) t.out,g.ceiling⟩,t.work+3⟩

theorem newCost (ss : Scales) (d : Fin h) :
    (g.rebuild ss).out.cost d = (narrowCost n ss (g.cost d)).out :=
  Slots.load _ _ d

include l

theorem validB : Bands.Valid ss := fun t m =>
  ⟨(l.scales t m).1,(l.scales t m).2.1,(l.scales t m).2.2.1⟩

theorem positiveB : 0 < n := by
  by_cases p : h = 0
  · rw [(l.embedding p).1]; decide
  exact Nat.lt_of_le_of_lt (Nat.zero_le _) (g.map.vertex ⟨0,Nat.pos_of_ne_zero p⟩).isLt

theorem enoughRoom (d : Fin h) (a : g.cost d ≠ (absent n : Int)) :
    (encode ss (g.cost d)).out.natAbs ≤ n*n ∧
    (encode ss (g.cost d)).out ≠ (absent n : Int) := by
  have b := Nat.le_trans (bounded (g.validB l) _) ((l.bounds d).resolve_left a)
  have c : n*n < absent n :=
    Nat.lt_succ_of_le (Nat.le_mul_of_pos_left _ (g.positiveB l))
  exact ⟨b,by omega⟩

theorem related : Relabel ss g.arcs (g.rebuild ss).out.arcs := by
  intro x y a
  constructor
  · rintro ⟨d,t,e,f,rfl⟩
    rw [newCost,narrowCost] at t ⊢
    split at t
    next q => exact (t q).elim
    next q => exact ⟨_,⟨d,q,e,f,rfl⟩,by rw [ite_eq_right q];rfl⟩
  rintro ⟨_,⟨d,q,e,f,rfl⟩,rfl⟩
  refine ⟨d,?_,e,f,?_⟩ <;> rw [newCost,narrowCost,ite_eq_right q]
  · exact (g.enoughRoom l d q).2
  rfl

theorem testB :
    (g.components.out = 1 → Reaches g.arcs) ∧
    (g.components.out ≠ 1 → IsDiameter g.arcs none) :=
  Signed.check_spec g.map (Index.fin n) (Index.fin h) g.cost (absent n) ⟨0,g.positiveB l⟩

theorem rebuilt (c : g.components.out = 1) : (g.rebuild ss).out.Directed := by
  obtain ⟨δ,σ,m,a,s,q,b,u⟩ := l.trips ((g.testB l).1 c)
  have z := transported (g.validB l) m a (g.related l)
  refine ⟨l.simple,l.embedding,l.sphere,l.euler,?_,l.small,?_,?_⟩
  · intro d
    rw [newCost,narrowCost]
    split
    next t => exact .inl t
    next t => exact .inr (g.enoughRoom l d t).1
  · intro x v p
    have i := (z x x).2 v p
    rwa [z.self] at i
  intro _
  refine ⟨σ,z,s,q,?_,u⟩
  intro x y w i j k e₁ e₂ e₃
  rw [← attained z e₁,← attained z e₂,← attained z e₃]
  exact b x y w

end Diameter.Instance
