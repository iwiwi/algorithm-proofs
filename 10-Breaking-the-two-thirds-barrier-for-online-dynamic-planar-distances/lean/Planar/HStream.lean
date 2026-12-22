module
public import Planar.HService

@[expose] public section

namespace Planar.SCPU.Heap
open Target

variable {n m k W P B J A Q : Nat} {v : Device} {s : Store} {g : Map n m k} {w : Weights m}

/-- Per-call safety, the worst edit and the worst query in an actual trace.
    The two accumulated clocks count updates and queries separately. -/
inductive Served (v : Device) (J Q : Nat) :
    Store → List (Request n m) → Store → List (Option Nat) → Nat → Nat → Prop where
  | done (s : Store) (h : Fits (v.cap n) s) : Served v J Q s [] s [] 0 0
  | edit {s : Store} {e x r xs t ds b q}
      (c : SafeCall (v.cap n) v.p.change s (.pair e.val x) false r)
      (u : r.cost ≤ J) (l : Served v J Q r.heap xs t ds b q) :
      Served v J Q s (.edit e x::xs) t ds (r.cost+b) q
  | ask {s : Store} {x y r xs d t ds b q}
      (c : SafeCall (v.cap n) v.p.ask s (.pair x.val y.val) true r)
      (u : r.cost ≤ Q) (a : r.result = (encode d : Int)) (l : Served v J Q r.heap xs t ds b q) :
      Served v J Q s (.ask x y::xs) t (d::ds) b (r.cost+q)

theorem Served.executed {xs : List (Request n m)} {t ds b q}
    (h : Served v J Q s xs t ds b q) :
    replay v s xs = some (t,ds.map (fun d => (encode d : Int)),b,q) := by
  induction h with
  | done => rfl
  | edit c _ _ ih => simp [replay,Device.edit,c.executed,ih]
  | ask c _ a _ ih => simp [replay,Device.ask,c.executed,ih,a]

theorem Service.run (h : Service g w v W P B J A Q)
    (xs : List (Request n m)) (l : ∀ x ∈ xs, SCPU.Valid W x)
    {u : Weights m} {b} (z : h.inv u s b) :
    ∃ t ds i j, Served v J Q s xs t ds i j ∧ i ≤ b + A*edits xs ∧
      j ≤ Q*(xs.length-edits xs) ∧ reply g u xs ds ∧ edits xs ≤ xs.length := by
  induction xs generalizing s u b with
  | nil => exact ⟨_,_,_,_,.done s (h.fits _ _ _ z),Nat.zero_le _,Nat.zero_le _,rfl,Nat.le_refl _⟩
  | cons r rs ih =>
    have a := l r List.mem_cons_self
    have y : ∀ x ∈ rs, SCPU.Valid W x := fun _ t => l _ (List.mem_cons_of_mem _ t)
    cases r with
    | edit e x =>
      obtain ⟨r,c,m,b',s',g⟩ := h.edit _ _ _ z e x a
      obtain ⟨t,ds,i,j,k,p,q,o,d⟩ := ih y g
      refine ⟨_,_,_,_,.edit s' m k,?_,?_,o,by simp [edits];omega⟩
      · rw [edits,Nat.mul_add,Nat.mul_one];omega
      rw [edits,List.length_cons,show rs.length+1-(1+edits rs) = rs.length-edits rs by omega]
      exact q
    | ask x y' =>
      obtain ⟨r,d,m,s',a',v,g⟩ := h.ask _ _ _ z x y'
      obtain ⟨t,ds,i,j,k,p,q,o,l⟩ := ih y g
      refine ⟨_,_,_,_,.ask s' m a' k,p,?_,⟨d,ds,rfl,v,o⟩,by simp [edits];omega⟩
      rw [edits,List.length_cons,show rs.length+1-edits rs = rs.length-edits rs+1 by omega,
        Nat.mul_succ]
      omega

def Answers (g : Map n m k) (w : Weights m) (v : Device)
    (W P B J A Q : Nat) :=
  v.words n ≤ P ∧ ∃ r, v.start g w = some r ∧ v.openCost n r ≤ P ∧
   SafeCall (v.cap n) v.p.init (Store.start (v.cap n)) (.tape (tape g w)) false r ∧
    ∀ xs : List (Request n m), (∀ x ∈ xs, SCPU.Valid W x) →
    ∃ t ds i j, replay v r.heap xs = some (t,ds.map (fun d => (encode d : Int)),i,j) ∧
      Served v J Q r.heap xs t ds i j ∧ i ≤ B + A*edits xs ∧
      j ≤ Q*(xs.length-edits xs) ∧ reply g w xs ds

theorem Service.correct (h : Service g w v W P B J A Q) :
    Answers g w v W P B J A Q := by
  obtain ⟨r,b,z,p,c,i⟩ := h.start
  refine ⟨h.space,r,c.executed,p,c,fun xs l => ?_⟩
  obtain ⟨t,ds,i,j,s,k,q,o,_⟩ := h.run xs l i
  exact ⟨t,ds,i,j,s.executed,s,by omega,q,o⟩

end Planar.SCPU.Heap
