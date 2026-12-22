module
public import Planar.QHeapCost
public import Planar.QWhole

@[expose] public section

namespace Planar.QFast
open Planar.QMinimum

structure Tile (V : Type) where
  n : Nat
  m : Nat
  row : Nat → V
  col : Nat → V
  price : Nat → Nat → Nat

inductive Page (V : Type) where
  | seed (v : V) (price : Option Nat)
  | rect (t : Tile V)

structure Frame where
  seen : Nat → Option Nat
  engine : Heap

variable {V : Type} {t : Tile V} {s : Frame} {H i j k : Nat}

def Tile.score (t : Tile V) : Score := fun i j => t.price i j

def Tile.nice (t : Tile V) := Monge t.score t.n t.m

def Frame.atRow (s : Frame) (i : Nat) := (s.seen i).getD 0

def Frame.offset (s : Frame) (i : Nat) := (s.atRow i : Int)

def running (t : Tile V) (s : Frame) : Set := fun i => i < t.n ∧ s.seen i ≠ none
def live (t : Tile V) (s : Frame) : Set := fun j => j < t.m ∧ s.seen (t.n+j) = none

def Aligned (t : Tile V) (s : Frame) :=
  Heap.Correct t.score s.offset t.n t.m (running t s) (live t s) s.engine

def blank : Frame := ⟨fun _ => none,⟨.void,.void,.clear⟩⟩

def enroll (s : Frame) (k a : Nat) : Frame :=
  ⟨fun j => if j = k then some a else s.seen j,s.engine⟩

def resize (s : Frame) (y : Heap) := Frame.mk s.seen y

def update (t : Tile V) (s : Frame) (k a : Nat) : Frame :=
  let z := enroll s k a
  if k < t.n then resize z (s.engine.insert t.score z.offset t.n t.m k)
  else resize z (s.engine.erase t.score s.offset t.n t.m (k-t.n))

def updateCost (t : Tile V) (s : Frame) (k a : Nat) :=
  let z := enroll s k a
  if k < t.n then s.engine.insertCost t.score z.offset t.n t.m k
  else s.engine.eraseCost t.score t.n t.m (k-t.n)

theorem enroll_other (s : Frame) {i k} (a : Nat) (ne : i ≠ k) :
    s.offset i = (enroll s k a).offset i := by simp [Frame.offset,Frame.atRow,enroll,ne]

theorem Heap.Correct.eq {d : Score} {u w : Nat → Int} {n m : Nat}
    {A B A' B' : Set} {x : Heap}
    (p : Heap.Correct d u n m A B x) (a : ∀ i, A i ↔ A' i) (b : ∀ j, B j ↔ B' j)
    (eq : u = w) : Heap.Correct d w n m A' B' x :=
  ⟨eq ▸ p.horiz,p.vert,eq ▸ p.cache,fun i => (p.row i).trans (a i),
    fun j => (p.col j).trans (b j)⟩

theorem Aligned.updated (h : Aligned t s) (M : t.nice) (bound : k < t.n+t.m)
    (fresh : s.seen k = none) (a : Nat) :
    Aligned t (update t s k a) := by
  unfold Aligned update
  dsimp only
  split
  · rename_i c
    have q := Heap.Correct.insert h M c (fun u => u.2 fresh)
      (fun j ne => enroll_other s a (k:=k) (i:=j) ne)
    refine Heap.Correct.eq q ?_ ?_ rfl
    · intro i
      simp only [Heap.added,running,resize,enroll]
      split <;> grind
    · intro j
      simp [live,resize,enroll,show t.n+j ≠ k by omega]
  · rename_i c
    have q := Heap.Correct.erase h M (j:=k-t.n) (by omega)
    -- The column stamp only changes an entry outside the row domain.
    let e := add t.score (enroll s k a).offset
    have hor := q.horiz.transfer (e:=e) (fun i v _ _ =>
      congrArg (fun z => z + _) (enroll_other s a (k:=k) (i:=i)
        (by have := (q.row _).mp v;unfold running at this;omega)))
    have mem := q.cache.transfer (Built.offset q.vert s.offset) (e:=e)
      (fun _ _ i h => congrArg (fun z => z + _) (enroll_other s a (k:=k) (i:=i)
        (by have := (q.row _).mp (Cache.picked_live h);unfold running at this;omega)))
      (g:=_) (fun _ _ => rfl)
    refine ⟨hor,q.vert,mem,fun i => (q.row _).trans ?_,fun j => (q.col _).trans ?_⟩
    · simp only [running,resize,enroll]
      split <;> grind
    · simp only [Heap.removed,live,resize,enroll]
      split <;> grind

theorem Aligned.update_bound (h : Aligned t s) (M : t.nice)
    (n : t.n.log2+1 ≤ H) (m : t.m.log2+1 ≤ H)
    (bound : k < t.n+t.m) (fresh : s.seen k = none) (a : Nat) :
    updateCost t s k a ≤ Heap.rate H := by
  unfold updateCost
  dsimp only
  split
  · exact Heap.Correct.insert_bound h M n m ‹_› (fun u => u.2 fresh)
      (fun _ ne => enroll_other s a ne)
  · exact Heap.Correct.erase_bound h M n m (by omega)


namespace Page

def size : Page V → Nat
  | .seed .. => 1
  | .rect t => t.n+t.m

def vertex : Page V → Nat → V
  | .seed v _,_ => v
  | .rect t,k => if k < t.n then t.row k else t.col (k-t.n)

def Valid : Page V → Prop
  | .seed .. => True
  | .rect t => t.nice

def height : Page V → Nat
  | .seed .. => 1
  | .rect t => max (t.n.log2+1) (t.m.log2+1)

def Ok : Page V → Frame → Prop
  | .seed ..,_ => True
  | .rect t,s => Aligned t s

def init : Page V → Frame
  | .seed .. => blank
  | .rect t => resize blank (Heap.start t.score t.n t.m)

def startCost : Page V → Nat
  | .seed .. => 1
  | .rect t => Heap.setupCost t.score t.n t.m

def put : Page V → Frame → Nat → Nat → Frame
  | .seed ..,s,k,a => enroll s k a
  | .rect t,s,k,a => update t s k a

def putCost : Page V → Frame → Nat → Nat → Nat
  | .seed ..,_,_,_ => 1
  | .rect t,s,k,a => updateCost t s k a

def front : Page V → Frame → Option (V × Nat)
  | .seed v z,s => if s.seen 0 = none then z.map (fun a => (v,a)) else none
  | .rect t,s => s.engine.top.map (fun x => (t.col x.2,s.atRow x.1 + t.price x.1 x.2))

def offer : Page V → Frame → V → Nat → Prop
  | .seed v z,s,y,c => s.seen 0 = none ∧ v = y ∧ z = some c
  | .rect t,s,y,c => ∃ i j, running t s i ∧ live t s j ∧ t.col j = y ∧ s.atRow i + t.price i j = c

variable {p : Page V} {k a c : Nat} {y : V}

theorem init_ok (m : p.Valid) : p.Ok p.init := by
  cases p with
  | seed => trivial
  | rect t =>
    refine Heap.Correct.eq (Heap.initial (d:=t.score) m blank.offset) ?_ ?_ rfl
    · intro i;simp [empty,running,blank,resize,init]
    · intro j;simp [Heap.all,live,blank,resize,init]

theorem init_empty (p : Page V) (k : Nat) : p.init.seen k = none := by cases p <;> rfl

theorem payment (m : p.Valid) (h : p.height ≤ H) : p.startCost ≤ (p.size+1)*Heap.rate H := by
  cases p with
  | seed => simp only [size,startCost,Heap.rate];omega
  | rect t =>
    obtain ⟨x,y⟩ := Nat.max_le.mp h
    exact Nat.le_trans (Heap.setup_bound (d:=t.score) m x y)
      (Nat.mul_le_mul_right _ (by rw [size];omega))

theorem valid_put (m : p.Valid) (o : p.Ok s) (b : k < p.size) (f : s.seen k = none)
    (a : Nat) : p.Ok (p.put s k a) := by
  cases p with
  | seed => trivial
  | rect => exact Aligned.updated o m b f a

theorem seen_put (p : Page V) (s : Frame) (k a j : Nat) :
    (p.put s k a).seen j = if j = k then some a else s.seen j := by
  cases p with
  | seed => rfl
  | rect => unfold put update;dsimp only;split <;> rfl

theorem put_bound (m : p.Valid) (o : p.Ok s) (h : p.height ≤ H)
    (b : k < p.size) (f : s.seen k = none) (a : Nat) :
    p.putCost s k a ≤ Heap.rate H := by
  cases p with
  | seed => simp only [putCost,Heap.rate];omega
  | rect =>
    obtain ⟨x,y⟩ := Nat.max_le.mp h
    exact Aligned.update_bound o m x y b f a

theorem offered (o : p.Ok s) (h : p.front s = some (y,c)) : p.offer s y c := by
  cases p with
  | seed v z =>
    rw [front] at h
    split at h
    · obtain ⟨a,q,e⟩ := Option.map_eq_some_iff.mp h
      cases e
      exact ⟨‹_›,rfl,q⟩
    · contradiction
  | rect t =>
    obtain ⟨x,q,e⟩ := Option.map_eq_some_iff.mp h
    cases e
    have w := Heap.Correct.sound o q
    exact ⟨_,_,w.1,w.2,rfl,rfl⟩

theorem minimum (o : p.Ok s) (h : p.offer s y c) :
    ∃ v a, p.front s = some (v,a) ∧ a ≤ c := by
  cases p with
  | seed v z =>
    obtain ⟨w,rfl,e⟩ := h
    exact ⟨v,c,by simp [front,w,e],Nat.le_refl _⟩
  | rect t =>
    obtain ⟨i,j,u,v,rfl,rfl⟩ := h
    obtain ⟨x,q,a⟩ := Heap.Correct.least o u v
    rw [front,q]
    refine ⟨_,_,rfl,?_⟩
    simp only [value,add,Frame.offset,Tile.score] at a

    omega

end Page

end Planar.QFast
