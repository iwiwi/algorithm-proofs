module

public import Interval.LiveCarry

@[expose] public section

namespace Interval.Live
open Direct
open OrderedKeys (Slots Tracks Tree Token finish)
variable {τ : Domain}

structure Core (τ : Domain) where
  tree : Tree τ
  frames : Frames τ
  slots : Slots τ

structure Transaction (τ : Domain) where
  core : Core τ
  work : Nat
  heap : Nat
  temp : Nat

def backing (w : Params) (age : Nat) (t : Tree τ) := 2048*(t.size+1)+Direct.factor w.w*age
def tilt (w : Params) (t : Tree τ) := (2*rebuildRate w)*t.credit

def account (w : Params) (age : Nat) (t : Tree τ) (s : Frames τ) :=
  backing w age t + tilt w t + fund w.w s

def roundRate (w : Params) := 300000*(line w)^2
def stageRate (w : Params) := 302000*(line w)^2

structure Active (w : Params) (X : Times τ) (age : Nat)
    (u : Core τ) (xs : Pool τ.T) (money : Nat) : Prop where
  valid : Valid w.n xs
  balanced : u.tree.balanced
  size : u.tree.size ≤ w.n+age
  slots : Tracks w u.slots xs
  layout : Layout w.w 0 u.frames
  room : weight u.frames = 2^(w.w+1)+age
  ledger : ∃ p c, Chain X u.tree 0 u.frames p c ∧ p.Perm xs ∧
    money + c = account w age u.tree u.frames

def finishStage (w : Params) (t : Tree τ) (slots : Slots τ)
    (xs : Pool τ.T) (v : Update τ) (fixed : Nat) : Transaction τ :=
  let u := carry w t 0 xs v.frames
  ⟨⟨t,u.frames,slots⟩,fixed+v.work+u.work,v.heap+u.heap,max v.temp u.temp⟩

def put (w : Params) (s : Core τ) (i : Job τ.T) : Transaction τ :=
  let g := s.tree.insert (finish i)
  let a := path (finish i) s.tree
  let v := reframe w a g.tree s.frames
  finishStage w g.tree (s.slots.set (some i) w.w i.key) [i] v (Meter.putPrice w (finish i) s.tree a g.moved.length)

def del (w : Params) (s : Core τ) (i : Job τ.T) : Transaction τ :=
  finishStage w s.tree (s.slots.set none w.w i.key) [] (pop w s.tree i s.frames) (3+2*line w)

def stage (w : Params) (s : Core τ) : Edit τ.T → Transaction τ
  | .put i => put w s i
  | .del k =>
    match s.slots.read w.w k with
    | none => ⟨s,1+line w,0,0⟩
    | some i => del w s i

def Staged (w : Params) (X : Times τ) (age : Nat) (xs : Pool τ.T) (money : Nat)
    (v : Transaction τ) :=
  v.heap ≤ 2*stackCap w ∧ v.temp ≤ 3*w.n ∧
  ∃ next, Active w X (age+1) v.core xs next ∧
    v.work+block w*next ≤ block w*(money+stageRate w)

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


theorem Active.short (a : Active w X age s xs money) (young : age ≤ w.n) :
    s.tree.height ≤ Direct.height w.w :=
  short_tree w a.balanced (by have := a.size; omega)

theorem account_le (bal : t.balanced) (short : t.height ≤ Direct.height w.w)
    (lay : Layout w.w 0 v.frames) (wt : weight v.frames = 2^(w.w+1)+age)
    (ch : Chain X t 0 v.frames p c) : c ≤ account w age t v.frames := by
  have cap := ch.cap short bal lay (Nat.zero_le _) (Nat.zero_le _) (by rw [Nat.zero_add,wt])
  rw [Nat.sub_zero] at cap
  unfold account backing
  omega

theorem carry_fee {n : Nat} (len : n ≤ w.w+2) :
    roundRate w+allocated w.w 0+2*(n+1) ≤ stageRate w := by
  have u : line w ≤ line w*line w := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  change n ≤ w.w+2 at len
  have le : n+1 ≤ 3*line w := by unfold line; omega
  have eq : Direct.reserve w.w 0 = line w * (2*(512*line w)+2) := by
    simp [Direct.reserve,line,Direct.factor]
  have c : Direct.factor w.w = 512*line w := rfl
  simp only [allocated,eq,c,Nat.pow_zero,Nat.mul_one,stageRate,roundRate,Nat.pow_two,
    Nat.mul_add,Nat.mul_left_comm (line w) 2,Nat.mul_left_comm (line w) 512]
  omega

theorem finish_price {k fixed cost time money c d v u a b e r f h : Nat}
    (prior : fixed+cost+k*(a+v) ≤ k*(money+c+r))
    (carry : time+k*(c+u) ≤ k*(d+v+e+b))
    (cap : r+e+b ≤ f) (ledger : h+d=a+u) :
    fixed+cost+time+k*h ≤ k*(money+f) := by
  have budget := Nat.mul_le_mul_left k cap
  have eq := congrArg (k*·) ledger
  simp only [Nat.mul_add] at prior carry budget eq ⊢
  omega

theorem finish_ok {slots : Slots τ}
    (world : World w X) (narrow : Narrow w) (young : age < w.n)
    (live : Valid w.n ys) (bal : t.balanced) (size : t.size ≤ w.n+(age+1))
    (handles : Tracks w slots ys) (lay : Layout w.w 0 v.frames)
    (wt : weight v.frames = 2^(w.w+1)+age)
    (ch : Chain X t 1 v.frames p c)
    (fit : Direct.Fits X t (xs++p)) (few : xs.length ≤ 1) (pm : (xs++p).Perm ys)
    (before : fixed + v.work + block w * account w (age+1) t v.frames ≤
      block w * (money+c+roundRate w))
    (heap : v.heap ≤ stackCap w) (temp : v.temp ≤ 3*w.n) :
    Staged w X age ys money (finishStage w t slots xs v fixed) := by
  have short := short_tree w bal (by omega)
  have room : 2^0 + weight v.frames < 2^(w.w+2) := by
    have := w.fits
    have := w.pos
    rw [wt,Nat.pow_add,Nat.pow_add]; omega
  let u := carry w t 0 xs v.frames
  obtain ⟨layout,we,q,d,chain,ordered,bill,peak,extra⟩ :=
    carry_ok world short bal (by omega) (r:=0) ch lay fit few room
  have bound := carry_fee lay.length
  have sz := live.2.1
  rw [← pm.length_eq,List.length_append] at sz
  have use := layout.grants_le narrow
  have total : weight u.frames = 2^(w.w+1)+(age+1) := by
    unfold u
    rw [we,wt,Nat.pow_zero]; omega
  have cap := account_le (v:=u) bal short layout total chain
  let h := account w (age+1) t u.frames - d
  have ledger : h+d = account w (age+1) t u.frames := Nat.sub_add_cancel cap
  refine ⟨?_,?_,h,⟨live,bal,size,handles,layout,total,q,d,chain,ordered.trans pm,ledger⟩,?_⟩
  · simp only [finishStage]; omega
  · simp only [finishStage]; omega
  · exact finish_price before bill bound ledger

end Interval.Live
