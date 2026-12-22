module
public import Planar.SOrigin

@[expose] public section

namespace Planar.SCPU
open Target QAugment QCircuit QCircuit.Layout QSplit QCap QArtificial Cell
variable {D E : Nat}

namespace Problem
variable (a : Problem D E) (w : Weights a.m)

theorem onFirst (e : Fin a.r) :
    amount a.k a.fee w (.edge (.start (e,false))) = if e.val < a.m then 0 else a.fee := by
  by_cases l : e.val < a.m <;> simp [amount,reverseArc,Part.ribbon,l,Part.map,price]

theorem onLast (e : Fin a.r) :
    amount a.k a.fee w (.edge (.stop (e,false))) = if e.val < a.m then 0 else a.fee := by
  by_cases l : e.val < a.m <;> simp [amount,reverseArc,Part.ribbon,l,Part.map,price]

theorem onWire (e : Fin a.r) :
    amount a.k a.fee w (.edge (.mid (e,false))) =
      if e.val < a.m then a.ribbonPrice w e else a.fee := by
  by_cases l : e.val < a.m <;> simp [amount,reverseArc,Part.ribbon,l,Part.map,price,ribbonPrice]

theorem unused (p : Part (Fin a.r)) :
    amount a.k a.fee w (.edge (p.map (fun e => (e,true)))) = a.fee := by
  cases p <;> simp [amount,reverseArc,Part.map,Part.ribbon]

theorem costs (l : a.legal w) : QPiece.Bounded a.board.p a.fee (a.prices w) :=
  QRoot.bounded a.g a.ok w l a.large

theorem assign (e : Fin a.m) (v : Nat) :
    letI : DecidableEq a.board.p.D := inferInstanceAs (DecidableEq (Incidence a.r))
    a.prices (set w e v) = set (a.prices w) (a.wire e) v :=
  assignment a.k a.fee w e v

end Problem

namespace Ctx
variable {I : Type} {G : Ctx I} {a : I → Problem D E} {w : ∀ i, Weights (a i).m}

theorem Given.wgt (g : G.Given a w) {e : ∀ i, Fin (a i).r} (l : G.Idx (fun i => (e i).val)) :
    G.Idx (fun i => (a i).ribbonPrice (w i) (e i)) := by
  refine ⟨(g.data (e:=e) l 4 (by decide)).same
      (fun i => congrArg nat ((a i).data (w i) (e i) 4 (by decide))),g.W.2.mono ?_⟩
  intro i
  unfold Problem.ribbonPrice
  split
  · exact g.valid i _
  · exact Nat.zero_le _

theorem Given.amount (g : G.Given a w) :
    G.ReadAt (fun i => SCPU.aug (a i).r) (fun i d => nat (QArtificial.amount (a i).k (a i).fee (w i) d)) := by
  unfold SCPU.aug
  apply ReadAt.ray
  case p =>
    apply ReadAt.part
    · apply ReadAt.port
      · intro J H f e h m
        have u := g.pull h
        exact ((Check.lt m u.m).choose (Idx.const H 0) u.fee).1.same
          (by intro j; dsimp only;rw [(a (f j)).onFirst];by_cases t : (e j).val < (a (f j)).m <;> simp [Dict.fin,t])
      · intro J H f e h m
        exact (g.fee.1.pull h).same (fun j => congrArg nat ((a (f j)).unused (w (f j)) (.start (e j))).symm)
    · apply ReadAt.port
      · intro J H f e h m
        have u := g.pull h
        exact ((Check.lt m u.m).choose (u.wgt (e:=e) m) u.fee).1.same
          (by intro j; dsimp only;rw [(a (f j)).onWire];by_cases t : (e j).val < (a (f j)).m <;> simp [Dict.fin,t])
      · intro J H f e h m
        exact (g.fee.1.pull h).same (fun j => congrArg nat ((a (f j)).unused (w (f j)) (.mid (e j))).symm)
    · apply ReadAt.port
      · intro J H f e h m
        have u := g.pull h
        exact ((Check.lt m u.m).choose (Idx.const H 0) u.fee).1.same
          (by intro j; dsimp only;rw [(a (f j)).onLast];by_cases t : (e j).val < (a (f j)).m <;> simp [Dict.fin,t])
      · intro J H f e h m
        exact (g.fee.1.pull h).same (fun j => congrArg nat ((a (f j)).unused (w (f j)) (.stop (e j))).symm)
  all_goals intro J H f e h m;exact g.fee.1.pull h

theorem Given.prices (g : G.Given a w) :
    G.ReadAt (fun i => (a i).board.d) (fun i d => nat ((a i).prices (w i) d)) := g.amount

end Ctx
end Planar.SCPU
