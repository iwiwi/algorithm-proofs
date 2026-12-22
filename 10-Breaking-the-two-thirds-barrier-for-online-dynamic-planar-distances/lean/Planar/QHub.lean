module
public import Planar.QPage

@[expose] public section

namespace Planar.QFast
open Planar.QMinimum Planar.QMinimum.Tree Planar.Credit

variable {V : Type} {n H i j k a : Nat}

structure Book (V : Type) where
  count : Nat
  get : Nat → Page V

structure Hub where
  state : Nat → Frame
  root : Tree

abbrev Key := Nat × Nat

namespace Book

variable (b : Book V) (x : Hub)
def valid (H : Nat) := ∀ i, i < b.count → (b.get i).Valid ∧ (b.get i).height ≤ H
def has (k : Key) := k.1 < b.count ∧ k.2 < (b.get k.1).size
def atKey (k : Key) := (b.get k.1).vertex k.2

def source (i : Nat) := (b.get i).front (x.state i)

def price : Score := fun i _ => (((b.source x i).map Prod.snd).getD 0 : Int)
def existsAt (i : Nat) := (b.source x i).isSome
def top : Option (V × Nat) := (x.root.pick 0).bind (b.source x)
def offer (v : V) (c : Nat) := ∃ i, i < b.count ∧ (b.get i).offer (x.state i) v c

def emptyHub : Hub := ⟨fun i => (b.get i).init,.void⟩

def initial : Hub :=
  let y := b.emptyHub
  ⟨y.state,plant (b.price y) 1 (b.existsAt y) (b.count.log2+1) 0 b.count⟩

def putState (k : Key) (a : Nat) : Hub :=
  let z := (b.get k.1).put (x.state k.1) k.2 a
  ⟨fun i => if i = k.1 then z else x.state i, x.root⟩

def step (k : Key) (a : Nat) : Hub :=
  let y := b.putState x k a
  ⟨y.state,change (b.price y) 1 k.1 (b.existsAt y k.1) (b.count.log2+1) 0 b.count x.root⟩

def seen (x : Hub) (k : Key) := (x.state k.1).seen k.2

structure Ok : Prop where
  slot : ∀ i, i < b.count → (b.get i).Ok (x.state i)
  main : Built (b.price x) 1 x.root 0 b.count
  live : ∀ i, x.root.rows i ↔ i < b.count ∧ b.existsAt x i = true

variable {b x} {k : Key} {v : V}

theorem single (d : Score) (n : Nat) : Monge d n 1 := by
  intro i j k l _ _ _ _
  omega

theorem start (q : b.valid H) : b.Ok b.initial := by
  have c := planted (single (b.price b.emptyHub) b.count) (Nat.le_refl _)
    (Heap.deep _) (b.existsAt b.emptyHub)
  refine ⟨fun i h => Page.init_ok (q i h).1,c.1,?_⟩
  intro i
  exact (c.2 i).trans (by simp [initial,existsAt,source])

theorem initial_seen (b : Book V) (k : Key) : seen b.initial k = none :=
  Page.init_empty _ _

theorem unchanged (b : Book V) (x : Hub) (k : Key) (a i : Nat) (ne : i ≠ k.1) :
    b.source (b.putState x k a) i = b.source x i := by simp [source,putState,ne]

theorem identical (b : Book V) (x : Hub) (k : Key) (a : Nat) :
    Apart (b.price x) (b.price (b.putState x k a)) k.1 1 := by
  intro j ne _ _
  simp only [price,unchanged b x k a j ne]

theorem Ok.next (p : b.Ok x) (q : b.valid H) (h : b.has k) (f : seen x k = none) (a : Nat) :
    b.Ok (b.step x k a) := by
  let y := b.putState x k a
  have c := p.main.edit (single (b.price y) b.count) (identical b x k a)
    (Nat.zero_le _) h.1 (Nat.le_refl _) (Heap.deep _) (b.existsAt y k.1)
  refine ⟨?_,c.1,?_⟩
  · intro i u
    change (b.get i).Ok (if i=k.1 then (b.get k.1).put (x.state k.1) k.2 a else x.state i)
    split
    · rename_i e;subst i
      exact Page.valid_put (q _ u).1 (p.slot _ u) h.2 f a
    · exact p.slot i u
  · intro i
    refine (c.2 i).trans ?_
    change _ ↔ i < b.count ∧ b.existsAt y i = true
    rw [p.live]
    by_cases ne : i = k.1
    · subst i
      simp [h.1]
    · simp [ne,existsAt,y,unchanged b x k a i ne]

theorem step_seen (b : Book V) (x : Hub) (k : Key) (a : Nat) (p : Key) :
    seen (b.step x k a) p = if p=k then some a else seen x p := by
  obtain ⟨i,j⟩ := k
  obtain ⟨l,r⟩ := p
  simp only [seen,step,putState,Prod.mk.injEq]
  split <;> simp_all [Page.seen_put]

theorem Ok.offered (p : b.Ok x) (z : b.top x = some (v,a)) : b.offer x v a := by
  obtain ⟨i,t,h⟩ := Option.bind_eq_some_iff.mp z
  have g := ((p.live i).mp (Cache.picked_live t)).1
  exact ⟨i,g,Page.offered (p.slot _ g) h⟩

theorem Ok.minimum (p : b.Ok x) (z : b.offer x v a) :
    ∃ w c, b.top x = some (w,c) ∧ c ≤ a := by
  obtain ⟨i,g,h⟩ := z
  obtain ⟨v',r,u,l⟩ := Page.minimum (p.slot _ g) h
  change b.source x i = _ at u
  have a : x.root.rows i := (p.live i).mpr ⟨g,by simp [existsAt,u]⟩
  obtain ⟨j,hit,m⟩ := (p.main.sound 0 (by decide)).get a
  have t := ((p.live j).mp m.1).2
  have q := (m.2 i a).le
  unfold existsAt at t
  cases e : b.source x j with
  | none => simp [e] at t
  | some y =>
    obtain ⟨w,c⟩ := y
    refine ⟨w,c,by simp [top,hit,e],?_⟩
    simp [price,e,u] at q
    omega

end Book
end Planar.QFast
