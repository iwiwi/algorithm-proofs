module

public import Fast.Grid

@[expose] public section
namespace Fast.Tab
open Inv Inv.RAM

def node : Code :=
  .bind 28 (4*(E.reg 27*sizeE)) parentCode
def stage : Code :=
  .bind 31 (E.reg 22*E.reg 25) (.repeat 27 (.reg 24) node)

structure Stage (a : Inv.Scale) (q : Modulus) (b d k p : ℕ) (xs : List ℕ) : Prop where
  grid : Grid a b (d*k) p
  perm : xs.Perm (List.range a.N)
  full : q.M ∣ b
  small : k ≤ q.s
  width : d*k ≤ q.R

structure StageArgs (b d k p : ℕ) (r : Tape) : Prop where
  multiplier : r 22=b
  radix : r 25=d
  arity : r 26=k
  count : r 24=p

structure Staged (q : Modulus) (m v : Heap) (b d k p : ℕ) (xs : List ℕ) (j : ℕ) : Prop where
  ready : Loaded q v
  input : v 0=m 0
  done : ∀ t, t < j*k → Holds q.R q.B (v 3) (place t (b*d)) (row xs b d t)
  left : ∀ t, j ≤ t → t < p →
    Holds q.R q.B (v 3) (place t (b*(d*k))) (row xs b (d*k) t)
  ans : v 1 0=m 1 0+total j (charge xs b d k)

variable {a : Inv.Scale} {q : Modulus} {m u v : Heap} {r : Tape}
  {b d p k i j t : ℕ} {xs : List ℕ}

theorem Stage.kp (s : Stage a q b d k p xs) : 0 < k :=
  Nat.pos_of_mul_pos_left s.grid.dp

theorem Stage.parent (s : Stage a q b d k p xs) (hj : j < p) :
    Parent a q (place j (b*(d*k))) (b*d) k d (row xs b (d*k) j) :=
  s.grid.parent s.perm hj s.full s.small s.width

theorem Staged.advance (s : Stage a q b d k p xs) (e : Staged q m v b d k p xs j)
    (hj : j < p) (tu : Loaded q u) (eu : u 0=v 0)
    (region : Region v u (place j (b*(d*k))) (loc (place j (b*(d*k))) (b*d) k))
    (hc : Children q u (place j (b*(d*k))) (b*d) k d (row xs b (d*k) j))
    (ha : u 1 0=v 1 0+charge xs b d k j) :
    Staged q m u b d k p xs (j+1) := by
  refine ⟨tu,eu.trans e.input,?_,?_,by rw [ha,e.ans,total_succ,add_assoc]⟩
  · intro t ht
    by_cases h : t < j*k
    · apply (e.done t h).congr q.Bp
      intro x hx
      have he := major_index (i:=0) hj s.kp
      rw [Nat.add_zero] at he
      rw [s.grid.next.length s.perm (h.trans he)] at hx
      have hl := place_later h (b*d)
      have hw : place (j*k) (b*d)=place j (b*(d*k)) := by unfold place; ring
      rw [hw] at hl
      apply region _ (Or.inl _)
      have := s.grid.next.sp
      omega
    have hi : t-j*k < k := by rw [Nat.succ_mul] at ht; omega
    have h' := (hc _ hi).2
    rw [minor _ _ _ _ hi,major_place,Nat.add_sub_of_le (by omega)] at h'
    exact h'
  intro t hl ht
  apply (e.left t (by omega) ht).congr q.Bp
  intro x _
  apply region _ (Or.inr _)
  rw [major_end]
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hl)).trans (Nat.le_add_right _ _)

theorem node_run (h : Fits a q) (f : Setup a q r) (s : Stage a q b d k p xs)
    (rd : r 25=d) (rk : r 26=k) (rc : r 31=b*d)
    (e : Staged q m v b d k p xs j) (hj : j < p)
    (ha : m 1 0+toll xs b d k p ≤ a.N*a.N) :
    ∃ u, Run a.w a.s node (put r 27 j) v u ((b*(d*k))/q.M*(2900*q.s+800*q.gates)) ∧
      Staged q m u b d k p xs (j+1) := by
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
  have ar : ParentArgs t (b*d) k d (put r1 28 t) := by
    constructor <;> simp +decide [r1,rd,rk,rc]
  have h' : v 1 0+charge xs b d k j ≤ a.N*a.N := by
    rw [e.ans,add_assoc,← total_succ]
    exact (Nat.add_le_add_left (total_prefix hj) _).trans ha
  obtain ⟨u,hu,tu,eu,ru,cu,au⟩ :=
    parent_run h cfg (s.parent hj) ar (e.left _ (le_refl _) hj) e.ready h'
  refine ⟨u,(Run.bind et hu).more ?_,e.advance s hj tu eu ru cu au⟩
  rw [g.length s.perm hj]
  have hp := (s.parent hj).positive
  rw [g.length s.perm hj] at hp
  change 7+_+1 ≤ _
  nlinarith [Nat.mul_pos hp q.sp]

def stageTime (a : Inv.Scale) (q : Modulus) := a.N/q.M*(3000*q.s+800*q.gates)

theorem Stage.groups (s : Stage a q b d k p xs) :
    p*(b*(d*k)/q.M)=a.N/q.M := by
  have hd : q.M ∣ b*(d*k) := dvd_mul_of_dvd_left s.full _
  rw [← Nat.mul_div_assoc _ hd,s.grid.cover]

theorem stage_run (h : Fits a q) (f : Setup a q r) (s : Stage a q b d k p xs)
    (ar : StageArgs b d k p r) (t : Loaded q m) (hc : Lines q.L q.B m xs b (d*k) p)
    (ha : m 1 0+toll xs b d k p ≤ a.N*a.N) :
    ∃ u, Run a.w a.s stage r m u (stageTime a q) ∧ Loaded q u ∧ u 0=m 0 ∧
      Lines q.L q.B u xs b d (p*k) ∧ u 1 0=m 1 0+toll xs b d k p := by
  have g := s.grid
  have es : Eval a.w a.s r m (E.reg 22*E.reg 25) (b*d) :=
    (Eval.regEq ar.multiplier (a.small g.bn)).mul (.regEq ar.radix (a.small g.next.dn))
      (a.small g.next.size)
  have f' := f.extend 31 (b*d) (by decide)
  have ep : Eval a.w a.s (put r 31 (b*d)) m (.reg 24) p :=
    .regEq (by simp +decide [ar.count]) (a.small g.pn)
  have h0 : Staged q m m b d k p xs 0 := ⟨t,rfl,by simp,fun j _ hj => hc j hj,by simp⟩
  obtain ⟨u,hu,eu⟩ := Run.loopState (p:=node) (i:=27)
    (fun j v => Staged q m v b d k p xs j) ((b*(d*k))/q.M*(2900*q.s+800*q.gates)) ep h0
    (fun j hj v e => node_run h f' s (by simp +decide [ar.radix])
      (by simp +decide [ar.arity]) put_eq e hj ha)
    (t:=3+2*p+p*(b*(d*k)/q.M*(2900*q.s+800*q.gates))) (by rfl)
  refine ⟨u,(Run.bind es hu).more ?_,eu.ready,eu.input,eu.done,eu.ans⟩
  simp only [stageTime,E.cost,← Nat.mul_assoc p,s.groups]
  have hp := (s.parent g.pp).positive
  rw [g.length s.perm g.pp] at hp
  have hn := Nat.le_mul_of_pos_right p hp
  rw [s.groups] at hn
  have h' := Nat.le_mul_of_pos_right (a.N/q.M) q.sp
  nlinarith [g.pp]

end Fast.Tab
