module

public import Two.Branch

@[expose] public section

namespace Two.Machine

open Cell

variable {δ : Nat} {I J : Type}

def stop (x : Cell) := pair (num 0) x
def more (env x : Cell) := pair (num 1) (pair env x)

/-- One loop iteration may use a nonconstant allowance. The iteration index
is for induction only. Program data consist of the old input and the value
of the state encoding function. -/
structure Loop (D : Context I) (J : Type) where
  root : J → I
  initial : I → J
  same : ∀ i, root (initial i) = i
  state : J → Cell
  potential : J → Nat
  bill : J → Nat

variable {D : Context I} {a : I → Cell} {m : I → Nat}

def Loop.ctx (L : Loop D J) : Context J := (D.pull L.root).plus L.state

def Loop.stateFast (L : Loop D J) : Fast δ L.ctx L.state :=
  Fast.last (D.pull L.root) _

def Loop.base (L : Loop D J) : Fast δ L.ctx (fun j => D.input (L.root j)) :=
  ((Fast.input D).pull L.root).plus _

def Loop.Step (L : Loop D J) (j : J) (v answer : Cell) : Prop :=
  (v = stop answer ∧ L.bill j ≤ L.potential j) ∨
  ∃ t, L.root t = L.root j ∧ v = more (D.input (L.root j)) (L.state t) ∧
    L.bill j + L.potential t ≤ L.potential j

def Loop.run (L : Loop D J) (start : Work δ D m (fun i => L.state (L.initial i)))
    (hb : ∀ i, L.potential (L.initial i) ≤ m i)
    {out : J → Cell} (body : Work δ L.ctx L.bill out)
    (law : ∀ j, L.Step j (out j) (a (L.root j))) :
    Work δ D m a := by
  have pos := body.pos
  apply start.bind
  obtain ⟨p,wp⟩ := body
  refine ⟨.loop p,?_⟩
  obtain ⟨k,hp⟩ := wp
  have exec : ∀ j, Within (D.size (L.root j)) (.loop p) (L.ctx.input j) (a (L.root j))
      ((k+1)*scale D (L.root j) δ * L.potential j) := by
    intro j
    induction j using (measure L.potential).wf.induction with
    | h j ih =>
      obtain ⟨t,h,u⟩ := hp j
      have pb := pos j
      have bd : t+D.size (L.root j) ≤ (k+1)*scale D (L.root j) δ * L.bill j := by
        have l := Nat.le_trans (scale_size D (L.root j) δ) (Nat.le_mul_of_pos_right _ pb)
        change t ≤ k*scale D (L.root j) δ * L.bill j at u
        rw [Nat.succ_mul,Nat.add_mul]
        omega
      rcases law j with ⟨e,le⟩ | ⟨t',r,e,le⟩
      · rw [e] at h
        exact ⟨_,.stop h,Nat.le_trans bd (Nat.mul_le_mul_left _ le)⟩
      · obtain ⟨v,g,z⟩ := ih t' (show L.potential t' < L.potential j by omega)
        change Run _ (.loop p) (pair (D.input (L.root t')) (L.state t')) _ _ at g
        rw [r] at g z
        rw [e] at h
        have q := Nat.mul_le_mul_left ((k+1)*scale D (L.root j) δ) le
        rw [Nat.mul_add] at q
        exact ⟨_,.more h g,by change t+v+D.size (L.root j)≤_; omega⟩
  refine ⟨k+1,fun i => ?_⟩
  obtain ⟨v,h,l⟩ := exec (L.initial i)
  change Run _ _ (pair (D.input (L.root (L.initial i))) _) _ _ at h
  rw [L.same] at h l
  exact ⟨_,h,Nat.le_trans l (Nat.mul_le_mul_left _ (hb i))⟩

def Work.stop (h : Work δ D m a) : Work δ D m (fun i => Machine.stop (a i)) :=
  ((Word.int D 0).read.weaken h.pos).both h

def Loop.more (L : Loop D J) {K : Type} (g : K → J)
    {cost : K → Nat} {s : K → Cell} (hs : Work δ (L.ctx.pull g) cost s) :
    Work δ (L.ctx.pull g) cost (fun i => Machine.more (D.input (L.root (g i))) (s i)) :=
  ((Word.int _ 1).read.weaken hs.pos).both (((L.base.pull g).weaken hs.pos).both hs)

def Work.reindex {E : Context J} (h : Work δ D m a) (g : J → I)
    (read : Fast δ E (fun j => D.input (g j))) (hsize : ∀ j, D.size (g j) = E.size j) :
    Work δ E (fun j => m (g j)) (fun j => a (g j)) := by
  apply (read.weaken (fun j => h.pos (g j))).thenDo
  refine ⟨h.code,?_⟩
  obtain ⟨k,u⟩ := h.bound
  refine ⟨k,fun j => ?_⟩
  have t := u (g j)
  unfold scale at t
  rw [hsize] at t
  exact t

end Two.Machine
