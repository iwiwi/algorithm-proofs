module
public import Reach.HistoryRun

@[expose] public section

/-! Input and operation environments expose data through encoded words. Bounds describe word values, independently of the number of records. -/
namespace Reach.Process
open Word Alg Model Routine
variable {I J X Y : Type} {Γ : Env I} {n k i j a b : Nat} {A U : Arcs} {L R : List Cmd}
variable {P R : Nat → Nat} [Store X] {V : Picture X}

theorem raw_bounded (B : List (Fin n × Fin n)) :
    valid (words n 3) (Alg.put (Word.raw B)) := by
  have z : n+2 ≤ words n 3 := by
    simpa [words,base] using words_mono n (show 1 ≤ 3 by decide)
  apply (valid_list (by omega)).mpr
  intro x h
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp h
  exact ⟨show v.1.val < _ by omega,show v.2.val < _ by omega⟩

theorem op_bounded (o : Op n) :
    valid (words n 3) (Alg.put (showOp o)) := by
  have z : n+2 ≤ words n 3 := by
    simpa [words,base] using words_mono n (show 1 ≤ 3 by decide)
  exact ⟨Nat.lt_of_le_of_lt (tag_size o.kind) (const_words ..),
    show o.a.val < _ by omega,show o.b.val < _ by omega⟩

theorem boot_bounded : bounded Source.n source := by
  exact ⟨3,fun f => ⟨show f.n < _ by
    have m := words_mono f.n (show 1 ≤ 3 by decide); simp [words,base] at *; omega,
    raw_bounded _⟩⟩

def cold := (⟨Source.n,source,boot_bounded⟩ : Env Source)

def Fits (P : Nat → Nat) (V : Picture X) :=
  bounded (Call.size (P:=P)) (fun j => V j.start j.log)

theorem ScalePeriod (sc : Scale a b P R k) : bounded id P := by
  refine ⟨2*k+2,fun n => ?_⟩
  have l := sc.enough n
  have r : 0 < R n := Nat.pos_of_ne_zero (fun h => by rw [h,Nat.mul_zero] at l; omega)
  have t := Nat.le_trans (Nat.le_mul_of_pos_right (P n) r) (sc.linear n)
  have m := Nat.pow_le_pow_left (Routine.logs n).2 k
  rw [←Nat.pow_mul] at m
  have u : P n ≤ (n+2)^(2*k+1) := by
    rw [Nat.pow_succ]
    exact Nat.le_trans t (Nat.mul_le_mul_right _ m)
  have z := words_double n (2*k+1)
  have y := words_pos n (2*k+1)
  change P n < words n (2*k+1+1)
  change P n ≤ words n (2*k+1) at u
  omega

theorem fits_args (v : Fits P V) (s : bounded id P) : bounded Call.size (args (P:=P) V) := by
  have r : bounded (Call.size (P:=P)) (fun j => P j.size-j.log.length) := by
    obtain ⟨c,q⟩ := s
    exact ⟨c,fun j => Nat.lt_of_le_of_lt (Nat.sub_le ..) (show P j.size < _ from q j.size)⟩
  have z : bounded (Call.size (P:=P)) (fun j => (j.size,j.start.raw)) :=
    boot_bounded.reindex Call.start
  have h : bounded (Call.size (P:=P)) Call.journal := by
    apply bounded.list
    refine ⟨3,fun j x m => ?_⟩
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp m; exact op_bounded _
  have t : bounded (Call.size (P:=P)) Call.cmd := ⟨3,fun j => op_bounded _⟩
  obtain ⟨c,q⟩ := (r.pair (z.pair (h.pair v))).pair t
  exact ⟨c,q⟩

def warm (v : Fits P V) (s : bounded id P) : Env (Call P) :=
  ⟨Call.size,args V,fits_args v s⟩

end Reach.Process
