module

public import Interval.DirectRates

@[expose] public section

/-!
Combine a handle dictionary, the current finish tree and all counter
versions. A stage contains one raw edit and one increment of the counter.
-/
namespace Interval.Direct
open OrderedKeys (Slots Tracks Tree Token finish)
variable {τ : Domain}

structure Core (τ : Domain) where
  tree : Tree τ
  frames : Frames τ
  slots : Slots τ

structure Transaction (τ : Domain) where
  core : Core τ
  work : Nat

def cash (d : Nat) (t : Tree τ) (s : Frames τ) (c : Nat) :=
  c + fund d s + skew d t.credit

structure Active (w : Params) (X : Times τ) (age : Nat)
    (u : Core τ) (xs : Pool τ.T) (money : Nat) : Prop where
  valid : Valid w.n xs
  balanced : u.tree.balanced
  size : u.tree.size ≤ w.n+age
  slots : Tracks w u.slots xs
  layout : Layout w.w 0 u.frames
  room : weight u.frames = 2^(w.w+1)+age
  ledger : ∃ p c, Chain X u.tree 0 u.frames p c ∧ p.Perm xs ∧
    money = cash w.w u.tree u.frames c

def finishStage (w : Params) (t : Tree τ) (slots : Slots τ)
    (xs : Pool τ.T) (v : Update τ) (fixed : Nat) : Transaction τ :=
  let u := carry w t 0 xs v.frames
  ⟨⟨t,u.frames,slots⟩,fixed+v.work+u.work⟩

def put (w : Params) (s : Core τ) (i : Job τ.T) : Transaction τ :=
  let g := s.tree.insert (finish i)
  let a := path (finish i) s.tree
  let v := reframe w a g.tree s.frames
  finishStage w g.tree (s.slots.set (some i) w.w i.key) [i] v (2+g.moved.length)

def del (w : Params) (s : Core τ) (i : Job τ.T) : Transaction τ :=
  finishStage w s.tree (s.slots.set none w.w i.key) [] (pop w s.tree i s.frames) 2

def stage (w : Params) (s : Core τ) : Edit τ.T → Transaction τ
  | .put i => put w s i
  | .del k =>
    match s.slots.read w.w k with
    | none => ⟨s,1⟩
    | some i => del w s i

def Staged (w : Params) (X : Times τ) (age : Nat) (xs : Pool τ.T) (money : Nat)
    (v : Transaction τ) :=
  v.work ≤ 10240*scale w.w w.n ∧
  ∃ next, Active w X (age+1) v.core xs next ∧
    v.work+next ≤ money+28672*rate w.w

variable {w : Params} {X : Times τ} {t : Tree τ} {v : Update τ}
  {p xs ys : Pool τ.T} {money age c fixed : Nat} {s : Core τ}

theorem Active.answer (a : Active w X age s xs money) :
    MaximumPacking xs (report s.frames) := by
  obtain ⟨_,_,ch,perm,_⟩ := a.ledger
  exact ch.answer.perm perm

theorem Active.contents (a : Active w X age s xs money) : (members s.frames).Perm xs := by
  obtain ⟨_,_,ch,perm,_⟩ := a.ledger
  exact ch.perm.trans perm

theorem Active.perm (a : Active w X age s xs money) (pm : xs.Perm ys) :
    Active w X age s ys money := by
  obtain ⟨live,bal,size,tracks,layout,room,p,c,ch,prev,eq⟩ := a
  refine ⟨⟨(pm.map _).nodup live.1, by rw [← pm.length_eq]; exact live.2.1,
    fun i m => live.2.2 _ (pm.symm.subset m)⟩,bal,size,?_,layout,room,p,c,ch,prev.trans pm,eq⟩
  intro k bound i
  rw [tracks k bound,pm.mem_iff]

theorem short_tree (w : Params) (bal : t.balanced) (size : t.size ≤ 2*w.n) :
    t.height ≤ height w.w := by
  apply bal.depth
  have := w.fits
  have := w.pos
  rw [Nat.pow_add]; omega

theorem Active.short (a : Active w X age s xs money) (young : age ≤ w.n) :
    s.tree.height ≤ height w.w :=
  short_tree w a.balanced (by have := a.size; omega)

theorem Active.bounds (a : Active w X age s xs money) (young : age < w.n)
    (ch : Chain X s.tree 0 s.frames p c) (perm : p.Perm xs) :
    s.frames.length ≤ w.n ∧ s.frames.length ≤ w.w+2 ∧ c ≤ factor w.w*(w.n+4*w.n) := by
  obtain ⟨lagged, len⟩ := a.layout.age a.room
  have short := a.short (Nat.le_of_lt young)
  have sz := a.valid.2.1
  rw [← perm.length_eq] at sz
  exact ⟨by omega,a.layout.length,Nat.le_trans (ch.cap short) (Nat.mul_le_mul_left _ (by omega))⟩

theorem finish_ok {slots : Slots τ}
    (world : World w X) (young : age < w.n)
    (live : Valid w.n ys) (bal : t.balanced) (size : t.size ≤ w.n+(age+1))
    (handles : Tracks w slots ys) (lay : Layout w.w 0 v.frames)
    (wt : weight v.frames = 2^(w.w+1)+age)
    (ch : Chain X t 1 v.frames p c)
    (fit : Fits X t (xs++p)) (few : xs.length ≤ 1) (pm : (xs++p).Perm ys)
    (before : fixed + v.work + cash w.w t v.frames c ≤ money + 24576*rate w.w)
    (cap : fixed + v.work + c ≤ 8192*scale w.w w.n) :
    Staged w X age ys money (finishStage w t slots xs v fixed) := by
  have short := short_tree w bal (by omega)
  have room : 2^0 + weight v.frames < 2^(w.w+2) := by
    have := w.fits
    have := w.pos
    rw [wt,Nat.pow_add,Nat.pow_add]; omega
  obtain ⟨layout,weight,q,d,chain,ordered,bill,peak⟩ :=
    carry_ok world short (r := 0) ch lay fit few room
  have le : v.frames.length ≤ w.w+2 := lay.length
  have bound := carry_cost le few
  have sz := live.2.1
  rw [← pm.length_eq] at sz
  have burst := carry_cap le sz (j := p.length) (by rw [List.length_append] at sz; omega)
  refine ⟨?_,cash w.w t (carry w t 0 xs v.frames).frames d,
    ⟨live,bal,size,handles,layout,?_,q,d,chain,ordered.trans pm,rfl⟩,?_⟩
  · simp only [finishStage]; omega
  · simp only [finishStage,weight,wt,Nat.pow_zero]; omega
  · simp only [finishStage,cash] at before ⊢
    omega

end Interval.Direct
