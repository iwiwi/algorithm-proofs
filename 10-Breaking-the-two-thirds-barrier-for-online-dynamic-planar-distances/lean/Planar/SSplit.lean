module
public import Planar.SLog
public import Planar.QBisect

@[expose] public section

namespace Planar.SCPU.Ctx
open Cell
universe u
variable {I J : Type u} {G : Ctx I} {H : Ctx J} {f : J → I}
    {n : I → Nat} {P : I → QBisect.Test}

/-- An implementation of an index-dependent predicate can be composed
    into the code of any of our traversals. In particular, its program
    in the traversal is fixed before the input or index is known. -/
def Probes (G : Ctx I) (P : I → QBisect.Test) :=
  ∀ ⦃J : Type u⦄ ⦃H : Ctx J⦄ ⦃f : J → I⦄ ⦃j : J → Nat⦄,
    Access G H f → H.Idx j → H.Test (fun w => P (f w) (j w))

theorem Probes.pull (a : G.Probes P) (h : Access G H f) : H.Probes (fun i => P (f i)) :=
  fun ⦃_ _ _ _⦄ p k => a (h.comp p) k

namespace Search

structure State (n : I → Nat) where
  i : I
  a : Nat
  b : Nat
  k : Nat
  lo : a ≤ b
  hi : b ≤ n i
  small : k ≤ (n i).log2+1

def ctx (G : Ctx I) (n : I → Nat) :=
  (G.use (State.i (n:=n))).extend fun s => pair (pair (nat s.a) (nat s.b)) (nat s.k)

theorem access (G : Ctx I) (n : I → Nat) :
    Access G (ctx G n) State.i := extend_access ..

theorem first (h : G.Count n) : (ctx G n).Idx State.a :=
  ⟨(ctx G n).here.right.left.left,
    (h.pull (access G n)).mono (fun s => Nat.le_trans s.lo s.hi)⟩

theorem last (h : G.Count n) : (ctx G n).Idx State.b :=
  ⟨(ctx G n).here.right.left.right,(h.pull (access G n)).mono (fun s => s.hi)⟩

theorem fuel (h : G.Count n) : (ctx G n).Idx State.k :=
  ⟨(ctx G n).here.right.right,((h.log.count.add (Count.const _ 1)).pull
    (access G n)).mono (fun s => s.small)⟩

def mid (s : State n) := (s.a+s.b)/2
def more (s : State n) := decide (0 < s.k) && decide (s.a < s.b)

abbrev Live (n : I → Nat) := {s : State n // more s = true}

theorem good (s : Live n) : 0 < s.val.k ∧ s.val.a < s.val.b := by
  simpa [more] using s.property

def next (P : I → QBisect.Test) (r : Live n) : State n :=
  let s := r.val
  let x := P s.i (mid s)
  ⟨s.i,if x then s.a else mid s + 1, if x then mid s else s.b,s.k-1,
   by have := (good r).2;unfold mid;dsimp only [s];split <;> omega,
   by have := s.hi;have := s.lo;unfold mid;split <;> omega,
   Nat.le_trans (Nat.sub_le ..) s.small⟩

def answer (P : I → QBisect.Test) (v : State n) :=
  (QBisect.go (P v.i) v.k v.a v.b).1

theorem result (P : I → QBisect.Test) (s : Live n) :
    answer P s.val = answer P (next P s) := by
  obtain ⟨k,a⟩ := good s
  unfold answer next
  dsimp only
  generalize eq : s.val.k = t
  cases t with
  | zero => omega
  | succ t =>
    rw [QBisect.go,ite_eq_left a]
    unfold mid
    cases h : P s.val.i ((s.val.a+s.val.b)/2) <;> simp [h]

theorem finished (P : I → QBisect.Test) (s : State n) (e : more s = false) :
    answer P s = s.a := by
  unfold answer
  cases h : s.k with
  | zero => rfl
  | succ k =>
    simp [more,h] at e
    rw [QBisect.go,ite_eq_right (by omega)]

theorem advance (x : G.Probes P) (h : G.Count n) :
    ((ctx G n).on (fun s => more s = true)).Fast (fun r => (ctx G n).env (next P r)) := by
  let f : Live n → State n := Subtype.val
  let K := (ctx G n).use f
  have a := (first h).use f
  have b := (last h).use f
  have i : K.Idx (fun r => mid r.val) := (a.add b).div (Idx.const _ 2)
  have e : Access G K (fun r => r.val.i) := ⟨fun _ => rfl,K.here.left⟩
  have q := x e i
  exact K.here.left.pair (((Idx.choose q a i.increment).1.pair (Idx.choose q i b).1).pair
    (((fuel h).use f).sub (Idx.const _ 1)).1)

theorem bounded (P : I → QBisect.Test) (s : State n) : answer P s ≤ n s.i := by
  by_cases p : more s = true
  · rw [show answer P s = answer P (next P ⟨s,p⟩) from result P ⟨s,p⟩]
    exact bounded P (next P ⟨s,p⟩)
  · rw [finished _ s (by simpa using p)]
    exact Nat.le_trans s.lo s.hi
termination_by s.k
decreasing_by
  simp only [next]
  simp [more] at p;omega

theorem run (x : G.Probes P) (h : G.Count n) : (ctx G n).Idx (answer P) := by
  have q := fuel h
  have flag : (ctx G n).Test more :=
    ((Idx.const _ 0).lt q).and ((first h).lt (last h))
  refine ⟨Paid.quick (whileFast flag (next P) (advance x h) ?_ ?_ (fun _ => rfl) ?_)
      (((h.log.add (Small.const _ 1)).use State.i).le (t:=State.k) State.small),
    (h.pull (access G n)).mono (bounded P)⟩
  · apply Fast.same ((first h).use Subtype.val).1
    intro r; rw [finished P r.val r.property]
  · intro r
    exact congrArg nat (result P r)
  · intro r
    have := good r
    simp [next]; omega

def init (n : I → Nat) (i : I) : State n :=
  ⟨i,0,n i,(n i).log2+1,Nat.zero_le _,Nat.le_refl _,Nat.le_refl _⟩

end Search

theorem bisect (x : G.Probes P) (h : G.Idx n) :
    G.Idx (fun i => (QBisect.find (P i) (n i)).1) :=
  (Search.run x h.2).pull (r:=Search.init n)
    ⟨fun _ => rfl,(((Idx.const G 0).1.pair h.1).pair h.log2.increment.1).add⟩

end Planar.SCPU.Ctx
