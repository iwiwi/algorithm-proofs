module
public import Reach.HistoryCompile

@[expose] public section

/-! The processor resolves the countdown and the physical reconstruction branch. Only the application-specific archive, ordinary edit and query remain. -/
namespace Reach.Process
open Word Alg Model Routine
variable {I J X Y : Type} {Γ : Env I} {n k i j a b : Nat} {A U : Arcs} {L R : List Cmd}
variable {P R : Nat → Nat} [Store X] {V : Picture X}

def asking (j : Call P) := j.op.kind = .ask
def editing (j : Call P) := ¬ asking j ∧ ¬ j.last

theorem fast_start (pr : Quick cold (fun f => P f.n))
    (v : Makes cold (fun f => V f []) coldCost) :
    Makes cold (fun f => encoded P V f []) coldCost :=
  ((pr.cost _).pair (((cold_n.pair cold_raw).cost _).pair (((empty (X:=Cmd) _).cost _).pair v))).eq
    (fun _ => rfl)

theorem fast_end (sc : Scale a b P R k) (v : Fits P V) (π : I → Call P)
    (s : Link (warm v (ScalePeriod sc)) Γ π)
    (y : ∀ i, (π i).op.kind ≠ .ask) (z : ∀ i, (π i).last)
    (length : ∀ f : Source, f.raw.length ≤ 7*f.n) :
    Makes Γ (fun i => reply V (π i)) (fun i => effort R (π i)) := by
  unfold Call.last at z
  have q := s.get (warm_read v _)
  have e := fast_replay q.first.second.first.second (q.second.cons q.first.second.second.first)
  have out := ((constant _ 1).cost _).pair (((constant _ 0).cost _).pair e)
  have h : ∀ i, effort R (π i) = P (π i).size * R (π i).size := by
    intro i; rw [effort,ite_eq_right (y i),ite_eq_left (z i)]
  apply Makes.slow (a:=fun i => ((π i).cmd::(π i).journal).length+(π i).start.raw.length)
  · apply out.eq
    intro i; rw [reply,ite_eq_right (y i),ite_eq_left (z i)]; rfl
  refine ⟨3,fun i => ?_⟩
  dsimp only; rw [h]
  have pos := scale_positive sc (π i).size
  have size := sc.enough (π i).size
  have root := Nat.le_mul_of_pos_right (P (π i).size) pos.2
  have fin : (π i).log.length + 1 = P (π i).size := z i
  have ar : (π i).start.raw.length ≤ 7*(π i).size := length _
  have p := Nat.pow_le_pow_left (large_log (Γ.size i)) 3
  have l := Nat.mul_le_mul_right (P (π i).size * R (π i).size + 1) p
  change 8 * _ ≤ bill (Γ.size i) 3 (P (π i).size * R (π i).size) at l
  rw [Call.journal,List.length_cons,List.length_map]
  omega

theorem fast_ask (v : Fits P V) (s : bounded id P) :
    Quick (warm v s) (fun j => decide (j.op.kind = .ask)) := by
  have h := (warm_read v s).second.first
  exact ((constant _ 3).le h).congr (by
    intro j; unfold Call.cmd showOp; simp [tag_test])

theorem fast_last (v : Fits P V) (s : bounded id P) :
    Quick (warm v s) (fun j => decide (j.log.length + 1 = P j.size)) := by
  have h := (warm_read v s).first.first
  apply (h.eqNat (constant _ 1)).congr
  intro j
  have z : j.log.length < P j.size := j.age
  change decide (P j.size - j.log.length = 1) = _
  exact decide_eq_decide.mpr (by omega)

end Reach.Process
