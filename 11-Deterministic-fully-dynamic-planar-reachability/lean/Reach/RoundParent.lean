module
public import Reach.RoundScan

@[expose] public section

/-! The stored parent is the identifier of a child in the contracted part. Equality of these identifiers reflects and preserves the partition. -/
namespace Reach.Bracket
open Flux Tape Thirds Pairs Alg
variable {V E : Type} {p : Ends V E} {r : Dart E → Dart E} {u : E → Nat} {v : V → Nat}
  {j : Dart E → Nat} {S : Foil.Sheet} {T : Foil.Tags} {L : List E} {U : List V}
  {B C : V → VertexTree V} {N M : Tree Nat} {x y z : V} {e b : E} {m : PredV E} {k i n : Nat}

variable [DecidableEq V]
namespace Stage
variable (s : Stage p r u v j S T L B N k)
  (a : selection p L B m) (t : Marks p v B N m M)
include s a t

omit s in
theorem next_rep (x : V) :
    ∃ y, atId M (partId v N x) = partId v N y ∧ contract p B m x = contract p B m y := by
  rcases choices a x with ⟨h,_⟩|⟨e,g,w,d⟩
  · exact ⟨x,by rw [atId,t.free _ h]; rfl,rfl⟩
  rw [atId,t.held _ _ g w,Option.getD_some,d,lower]
  rcases Nat.le_total (partId v N (p e).1) (partId v N (p e).2) with l|l
  · exact ⟨(p e).1,Nat.min_eq_left l,(joined a g (.inl rfl)).symm⟩
  exact ⟨(p e).2,Nat.min_eq_right l,(joined a g (.inr rfl)).symm⟩

theorem contracts (x y : V) :
    atId M (partId v N x) = atId M (partId v N y) ↔ contract p B m x = contract p B m y := by
  constructor
  · intro h
    obtain ⟨u,l,b⟩ := next_rep a t x
    obtain ⟨z,d,f⟩ := next_rep a t y
    have r := (s.key.ids u z).mp (l.symm.trans (h.trans d))
    exact b.trans ((Pairs.constant a (s.parts.eq.mp r)).trans f.symm)
  intro h
  have w := (made s.parts a).co.mpr h
  unfold cell at w
  rcases choices a x with ⟨_,g⟩|⟨e,l,r,g⟩ <;> rw [g] at w
  · rw [(s.key.ids x y).mpr (s.parts.mark.mp w)]
  rw [atId,atId,t.held _ _ l r,t.held _ _ l ((all_hits s.parts).mp w)]
  rfl

end Stage

end Reach.Bracket
