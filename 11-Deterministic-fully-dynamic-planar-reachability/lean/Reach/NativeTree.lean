module
public import Reach.ToPiece

@[expose] public section

/-! Extract the whole connected component and its local hierarchy
from the one on the fixed pool. -/
namespace Reach.Pairs
open Thirds Tape Flux Patch
variable {V E Y J F : Type} [DecidableEq V] [DecidableEq Y]
  {p : Ends V E} {q : Ends Y J} {ι : Y → V} {η : J → E}
  {s : State F E} {L : List E} {U : List V} {B C : V → VertexTree V}
  {N : V → Nat} {a : Signal V} {u : Point Y J → Nat} {v : VertexTree V}
  {n w : Nat} {x : V} {y : Y}
variable {A : List J}

omit [DecidableEq V] [DecidableEq Y] in
theorem in_piece (d : Piece p s q ι η) (h : Path (links p s.tree) (ι y) x) : ∃ v, ι v = x := by
  induction h with
  | nil => exact ⟨_,rfl⟩
  | step _ l ih =>
    obtain ⟨v,rfl⟩ := ih
    obtain ⟨_,t,h⟩ := l
    obtain ⟨u,z,_⟩ := d.follow t h
    exact ⟨_,z⟩

omit [DecidableEq V] [DecidableEq Y] in
theorem tree_path (d : Piece p s q ι η) (f : Full q A) (m : Managed p w s) (u v : Y) :
    Path (links p s.tree) (ι u) (ι v) := by
  apply (span_extend f (fun e _ => d.spans m e) u v).map ι
  rintro a b ⟨e,t,h⟩
  exact .edge ⟨_,t,d.transmit h⟩

theorem extract_tree (d : Piece p s q ι η) (f : Full q A) (m : Managed p w s)
    (g : ∀ y, u (.inl y) = N (ι y)) (l : tracks p U s.tree B) (y : Y)
    (size : U.length ≤ n) :
    ∃ v : VertexTree Y, v.valid q (localTree s η) ∧ v.set = ones ∧ v.height+1 ≤ 31*scale n 1 ∧
      ∀ r, v.display u = render N (B (ι r)) := by
  obtain ⟨L,P,b,h⟩ := l
  have z := roots P h
  have cover : contains (B (ι y)).set ι := by
    intro x t
    apply in_piece (y:=y) d
    rw [b]; exact (z.components _ _).mp t
  obtain ⟨v,j,t,o,q'⟩ := to_piece d b g (z.valid _) (z.genuine _) cover
  have reach (r : Y) : cell B (ι y) (ι r) = true := by
    rw [z.components,← b]
    exact tree_path d f m _ _
  refine ⟨v,t,?_,?_,?_⟩
  · rw [j]; exact funext reach
  · rw [o]; exact Nat.le_trans (Nat.succ_le_succ (z.height _)) (levels size)
  intro r
  rw [z.same _ _ (reach r)]
  exact q'

end Reach.Pairs
