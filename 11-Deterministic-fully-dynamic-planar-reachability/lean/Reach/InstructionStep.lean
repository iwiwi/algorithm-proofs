module
public import Reach.StageCommand

@[expose] public section

/-! The same code handles queries, ordinary updates and phase resets. The final halt is charged when compiling these blocks. -/
namespace Reach.Word
open Model
variable {w s t u i j k n : Nat} {M N Q : Mem} {p : Code}
variable {f g : Block} {a b c : Nat} {op : BOp}
variable {lo a b c e i j p q r x0 y0 z0 : Nat} {x y z : Data} {d h : Term}
variable {D : Nat} {L R : List (Nat × Nat)}
variable {o : Op n}

def route (D : Nat) (d : Term) := Block.cond 12 0 rollback
  (.cond 10 zero install (refresh D d))

def online (D : Nat) (d h : Term) := stage h ;; route D d

structure Limit (D : Nat) (d h : Term) : Prop where
  fixed : 13 ≤ D
  cold : 9+d.width ≤ D
  warm : 9+h.width ≤ D

theorem Limit.low (p : Limit D d h) (n : Nat) : 13 ≤ floorAt D n :=
  Nat.le_trans p.fixed (Nat.le_add_right ..)

theorem Limit.ask (p : Limit D d h) (r : Live w s D n M x) (k : o.kind = .ask)
    (f : Eval (2^w) h (request x o) t (test a b y)) (c : M ptr+6+2*t < s) :
    ∃ N, Spent w s (online D d h) (command M o) N (10*t+30) ∧
      Live w s D n N x ∧ N ptr = M ptr ∧ N 0 = b := by
  obtain ⟨U,A,q,l⟩ := stage_run r p.fixed p.warm f c
  obtain ⟨N,B,v,e,z⟩ := q.rollback r p.fixed
  have m := p.low n
  have g := q.ready.ok
  have y : U 12 ≤ U 0 := by rw [q.cmp,q.which,tag_test]; exact k
  exact ⟨N,A.join (B.spent.yes (g.slot (by omega)) (g.slot (by omega)) y _),v,e,z⟩

theorem Limit.patch (p : Limit D d h) (r : Live w s D n M x) (k : o.kind ≠ .ask)
    (f : Eval (2^w) h (request x o) t (test 0 b y)) (c : M ptr+6+2*t < s) :
    ∃ N, Spent w s (online D d h) (command M o) N (10*t+30) ∧
      Live w s D n N y ∧ N ptr ≤ M ptr+6+2*t := by
  obtain ⟨U,A,q,l⟩ := stage_run r p.fixed p.warm f c
  obtain ⟨N,B,v,e⟩ := q.ready.install (by have := p.fixed; omega)
  have m := p.low n
  have g := q.ready.ok
  have y : ¬U 12 ≤ U 0 := by rw [q.cmp,q.which,tag_test]; exact k
  have j : U 10 ≤ U zero := by rw [q.flag]; exact Nat.zero_le _
  have z := B.spent.yes (g.slot (by omega)) (g.slot (by unfold zero; omega)) j (refresh D d)
  exact ⟨N,A.join (z.no (g.slot (by omega)) (g.slot (by omega)) y rollback),v,by omega⟩

theorem Limit.reset (p : Limit D d h) (r : Live w s D n M x) (k : o.kind ≠ .ask)
    (f : Eval (2^w) h (request x o) t (test 1 b (Alg.put L))) (c : M ptr+6+2*t < s)
    (v₁ : Eval (2^w) d (graph n L) u y) (v₂ : floorAt D n + 6*L.length+4+2*u < s)
    (v₃ : D+2*L.length ≤ floorAt D n) :
    ∃ N, Spent w s (online D d h) (command M o) N (10*t+38*L.length+10*u+58) ∧
      Live w s D n N y ∧ N ptr ≤ floorAt D n + 6*L.length+4+2*u := by
  obtain ⟨U,A,q,l⟩ := stage_run r p.fixed p.warm f c
  obtain ⟨N,B,v,e⟩ := q.ready.refresh p.cold v₁ v₂ v₃
  have m := p.low n
  have g := q.ready.ok
  have y : ¬U 12 ≤ U 0 := by rw [q.cmp,q.which,tag_test]; exact k
  have j : ¬U 10 ≤ U zero := by rw [q.flag,g.zeroed]; decide
  have z := B.no (g.slot (by omega)) (g.slot (by unfold zero; omega)) j install
  exact ⟨N,(A.join (z.no (g.slot (by omega)) (g.slot (by omega)) y rollback)).bump
    (by omega),v,e⟩

end Reach.Word
