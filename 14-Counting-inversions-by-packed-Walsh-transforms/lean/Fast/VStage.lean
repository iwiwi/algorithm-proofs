module

public import Fast.VLevel

@[expose] public section
namespace Fast.Vec
open Inv Inv.RAM Fast.Tab

def splitNode : Code :=
  .bind 28 (4*(E.reg 27*sizeE)) distribute
def splitStage : Code :=
  .bind 31 (E.reg 22*E.reg 25) <| .bind 25 (E.reg 25*E.reg 56) <|
  .repeat 27 (.reg 24) splitNode

def levelCost (a : Inv.Scale) (q : Modulus) := a.N/q.M*(3400*q.s+800*q.gates)

variable {a : Inv.Scale} {q : Modulus} {m u v : Heap} {r : Tape}
  {b n d p k i j : ℕ} {xs : List ℕ}

theorem node_run (h : Fits a q) (f : Setup a q r) (s : Step a q xs b n d k p)
    (rd : r 25=d*baseC q.toSlice) (rk : r 26=k) (rc : r 31=b*d)
    (e : Progress q m v xs b n d k p j) (hj : j < p) :
    ∃ u, Run a.w a.s splitNode (put r 27 j) v u ((b*(d*k))/q.M*(3200*q.s+800*q.gates)) ∧
      Progress q m u xs b n d k p (j+1) := by
  let r1 := put r 27 j
  let t := place j (b*(d*k))
  have g := s.grid
  have ek : Eval a.w a.s r1 v (.reg 26) k :=
    .regEq (by simp +decide [r1,rk]) (h.small (s.small.trans q.s_lt.le))
  have ec : Eval a.w a.s r1 v (.reg 31) (b*d) :=
    .regEq (by simp +decide [r1,rc]) (a.small g.next.size)
  have es : Eval a.w a.s r1 v sizeE (b*(d*k)) := by
    have e' : k*(b*d)=b*(d*k) := by ring
    exact (ek.mul ec (a.small (e'.symm ▸ g.size))).change e'
  have ej : Eval a.w a.s r1 v (.reg 27) j := .regEq put_eq (a.small (hj.le.trans g.pn))
  have et := evalPlace _ _ ej es ((Nat.mul_le_mul_right _ hj.le).trans g.cover.le)
  have cfg := (f.extend 27 j (by decide)).extend 28 t (by decide)
  have ar : ParentArgs t (b*d) k (d*baseC q.toSlice) (put r1 28 t) := by
    constructor <;> simp +decide [r1,rd,rk,rc]
  obtain ⟨u,hu,tu,eu,ru,cu⟩ := distribute_run h cfg (s.old hj) (s.updated hj) ar
    (e.left _ (le_refl _) hj) e.ready
  refine ⟨u,(Run.bind et hu).more ?_,e.after s hj tu eu ru cu⟩
  have hp := (s.old hj).positive
  rw [stripe_length g s.perm hj] at hp ⊢
  change 7+_+1 ≤ _
  nlinarith [Nat.mul_pos hp q.sp]

theorem stage_run (h : Fits a q) (f : Setup a q r) (s : Step a q xs b n d k p)
    (ar : StageArgs b d k p r) (rx : r 56=baseC q.toSlice) (t : Ready q m)
    (hc : Streams q m xs b n (d*k) p) :
    ∃ u, Run a.w a.s splitStage r m u (levelCost a q) ∧ Ready q u ∧ u 0=m 0 ∧
      Streams q u xs b n d (p*k) := by
  have g := s.grid
  have es : Eval a.w a.s r m (E.reg 22*E.reg 25) (b*d) :=
    (Eval.regEq ar.multiplier (a.small g.bn)).mul (.regEq ar.radix (a.small g.next.dn))
      (a.small g.next.size)
  have ht := (s.old g.pp).bn
  have er : Eval a.w a.s (put r 31 (b*d)) m (E.reg 25*E.reg 56) (d*baseC q.toSlice) :=
    (Eval.regEq (by simp +decide [ar.radix]) (a.small g.next.dn)).mul
      (.regEq (by simp +decide [rx]) (h.small ((base_le _).trans q.R_lt.le)))
      (h.small (ht.trans q.R_lt.le))
  have f' := (f.extend 31 (b*d) (by decide)).extend 25 (d*baseC q.toSlice) (by decide)
  have ep : Eval a.w a.s (put (put r 31 (b*d)) 25 (d*baseC q.toSlice)) m (.reg 24) p :=
    .regEq (by simp +decide [ar.count]) (a.small g.pn)
  have h0 : Progress q m m xs b n d k p 0 := ⟨t,rfl,by simp [Streams],fun j _ hj => hc j hj⟩
  obtain ⟨u,hu,eu⟩ := Run.loopState (p:=splitNode) (i:=27)
    (fun j v => Progress q m v xs b n d k p j) ((b*(d*k))/q.M*(3200*q.s+800*q.gates)) ep h0
    (fun j hj v e => node_run h f' s put_eq (by simp +decide [ar.arity]) (by simp) e hj)
    (t:=3+2*p+p*(b*(d*k)/q.M*(3200*q.s+800*q.gates))) (by rfl)
  refine ⟨u,(Run.bind es (.bind er hu)).more ?_,eu.ready,eu.input,eu.done⟩
  simp only [levelCost,E.cost,← Nat.mul_assoc p,s.groups]
  have hp := (s.old g.pp).positive
  rw [stripe_length g s.perm g.pp] at hp
  have hn := Nat.le_mul_of_pos_right p hp
  rw [s.groups] at hn
  have h' := Nat.le_mul_of_pos_right (a.N/q.M) q.sp
  nlinarith [g.pp]

end Fast.Vec
