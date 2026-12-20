module

public import Interval.StepMachine

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

/- One subroutine evaluation, before the caller resumes. Time is the
number of transitions of the single small-step loop. Peak counts every
suspended frame and all exclusive buffers in those frames. -/
inductive Trip (P : Code τ) : {a : Port} → Instr τ a → Payload τ a → Nat → Nat → Prop where
  | ret {a} (v : Payload τ a) : Trip P (.ret v) v 1 (1+resultCells a v)
  | go {a} {q : Req τ a} {v n h} : Trip P (P.dispatch q) v n h →
      Trip P (.go q) v (1+n) (max (1+q.buffers) h)
  | push {a b} {q : Req τ a} {k : Frame τ a b} {v y n h m g} :
      Trip P (.go q) v n h → Trip P (P.resume k v) y m g →
      Trip P (.push q k) y (1+n+m) (max (h+k.charge) g)

variable {a b c : Port} {P : Code τ} {x : Instr τ a} {v : Payload τ a} {n h t m : Nat}

theorem Trip.initial (r : Trip P x v n h) : x.space ≤ h := by
  induction r with
  | ret => exact Nat.le_refl _
  | go => exact Nat.le_max_left ..
  | push _ _ il _ =>
    simp only [Instr.space] at il ⊢
    omega

theorem Trip.steps (r : Trip P x v n h) (s : Stack τ b a) :
    Steps P (.live x s) (delivered P v s) n (h+s.space) := by
  induction r with
  | ret v => exact .one (.ret v) s
  | @go a q v n h _ ih =>
    have z := Steps.append (Steps.one (.go q) s) (ih s)
    simp only [scratch,Instr.space] at z
    rwa [Nat.add_max_add_right] at z
  | @push i j q k v y n h m g first _ il ir =>
    have z := Steps.append (Steps.append (Steps.one (.push q k) s) (il (.more k s))) (ir s)
    have le := first.initial
    simp only [Instr.space] at le
    simp only [scratch,Instr.space,Stack.space] at z
    rw [show max (h+k.charge) g+s.space =
      max (max (1+q.buffers+k.charge+s.space) (h+(k.charge+s.space))) (g+s.space) by omega]
    exact z

def execute (P : Code τ) (fuel : Nat) (q : Req τ a) : Reading τ a :=
  drive P fuel (.live (.go q) .empty) 0 0

theorem Trip.execute {q : Req τ a} (r : Trip P (.go q) v n h) (enough : n ≤ t) :
    Engine.execute P t q = ⟨.halt v,n,h⟩ := by
  have y := (r.steps (Stack.empty (r:=a))).drive (t-n) 0 0
  simpa only [Engine.execute,Nat.add_sub_of_le enough,Nat.zero_add,Nat.zero_max,
    delivered,drive_halt,Stack.space,Nat.add_zero] using y

def Bound (P : Code τ) (x : Instr τ a) (v : Payload τ a) (time peak : Nat) :=
  ∃ n h, Trip P x v n h ∧ n ≤ time ∧ h ≤ peak

theorem Bound.relax (r : Bound P x v n h) (time : n ≤ t) (peak : h ≤ m) :
    Bound P x v t m := by
  obtain ⟨_,_,s,g,f⟩ := r
  exact ⟨_,_,s,Nat.le_trans g time,Nat.le_trans f peak⟩

theorem Bound.ret (v : Payload τ a) :
    Bound P (.ret v) v 1 (1+resultCells a v) :=
  ⟨_,_,.ret v,Nat.le_refl _,Nat.le_refl _⟩

theorem Bound.go {q : Req τ a} (r : Bound P (P.dispatch q) v n h) :
    Bound P (.go q) v (1+n) (max (1+q.buffers) h) := by
  obtain ⟨_,_,s,g,f⟩ := r
  exact ⟨_,_,.go s,by omega,by omega⟩

theorem Bound.push {q : Req τ a} {k : Frame τ a b} {y : Payload τ b}
    (r : Bound P (.go q) v n h) (s : Bound P (P.resume k v) y t m) :
    Bound P (.push q k) y (1+n+t) (max (h+k.charge) m) := by
  obtain ⟨_,_,u,i,j⟩ := r
  obtain ⟨_,_,w,d,e⟩ := s
  exact ⟨_,_,.push u w,by omega,by omega⟩

end Engine
end Interval.Live
