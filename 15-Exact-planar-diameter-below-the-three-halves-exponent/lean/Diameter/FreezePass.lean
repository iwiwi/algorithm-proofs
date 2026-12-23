module

public import Diameter.Freeze

@[expose] public section

namespace Diameter.Multiple

open Planar.QCircuit PathOrder Climb

abbrev Parents (V D : Type) := V → Meter (Arc V D)

structure Matches {V D : Type} {A : Layout V D} {w : D → Int} {order : D → Nat}
    (P : Paths A w order) (I : Instance V D) (k : Nat) (s : V) (data : Parents V D) : Prop where
  fromList : ∀ x ∈ I.nodes, (data x).out ∈ I.arcs
  chosen : ∀ x ∈ I.nodes, Chosen P s x (data x).out
  cheap : ∀ x ∈ I.nodes, (data x).work ≤ k+3

variable {V D F : Type} {A : Layout V D} {face : D → F}
  {w : D → Int} {order ord : D → Nat} {P : Paths A w order} {I : Instance V D}
  {n h f m l r i k : Nat} {L : A.Listing face m} {K : V → Nat}
  {x y : V} {T : Table V D} {xs : List V} {a b : Parents V D}

def Earlier (P : Paths A w order) (s x y : V) := P.dist s y ≤ P.dist s x

structure Down (P : Paths A w order) (s : V) (I : Instance V D) (xs : List V) : Prop where
  sub : xs ⊆ I.nodes
  nd : xs.Nodup
  desc : xs.Pairwise (Earlier P s)
  closed : ∀ x ∈ xs, ∀ y ∈ I.nodes, P.dist s y < P.dist s x → y ∈ xs

variable {s : V}

theorem Down.tail (ok : Down P s I (x::xs)) : Down P s I xs := by
  obtain ⟨first,rest⟩ := List.pairwise_cons.mp ok.desc
  refine ⟨fun _ m => ok.sub (.tail _ m),(List.nodup_cons.mp ok.nd).2,rest,?_⟩
  intro u m v r lt
  have le := first _ m
  exact (List.mem_cons.mp (ok.closed u (.tail _ m) v r lt)).resolve_left
    (fun eq => by subst v; unfold Earlier at le; omega)

theorem Down.smaller (ok : Down P s I (x::xs)) (a : y ∈ I.nodes)
    (lt : P.dist s y < P.dist s x) : y ∈ xs :=
  (List.mem_cons.mp (ok.closed x (.head _) y a lt)).resolve_left
    (fun eq => by subst y; omega)

variable [DecidableEq D] [Inhabited D]

def setTag (ord : D → Nat) (e g : Arc V D) (p : Option (Slot V D)) : Slot V D :=
  if e.last = g.last then tag ord e (p.getD default)
  else ⟨e.last,g.last,none⟩

def freeze (K : V → Nat) (ord : D → Nat) (a b : Parents V D) :
    List V → Meter (Table V D)
  | [] => ⟨.empty,1⟩
  | x::xs =>
    let t := freeze K ord a b xs
    let e := a x
    let g := b x
    let p := see K t.out e.out.tail
    (t.out.put (K x) (some (setTag ord e.out g.out p.out))).add
      (t.work+e.work+g.work+p.work+6)

theorem decide_spec (q : Slice P I L l r) (S : A.Sphere face n h f)
    (ω : Numbered A ord)
    (aa : Matches P I k (L.point l) a) (bb : Matches P I k (L.point r) b)
    (seq : Down P (L.point l) I (x::xs))
    (old : Recorded P L l r K T xs) :
    let p := setTag ord (a x).out (b x).out (see K T (a x).out.tail).out
    Correct P L l r x p ∧ Ends K T p := by
  have m := seq.sub (List.mem_cons_self ..)
  have one := aa.chosen x m
  have two := bb.chosen x m
  dsimp only [setTag]
  split
  next eq =>
    obtain ⟨id,mem⟩ := q.combine (aa.fromList x m) (bb.fromList x m) one two eq
    rw [←id] at two
    have lt : P.dist (L.point l) (a x).out.tail < P.dist (L.point l) x := by
      have := one.pos
      have := one.tight
      omega
    obtain ⟨p,hit,ok,done⟩ := old.stored _ (seq.smaller mem lt)
    rw [hit,Option.getD_some]
    exact ⟨q.tagged S ω (aa.fromList x m) mem one two ok,Ends.attach hit done⟩
  next diff =>
    exact ⟨⟨one.final,two.final,by simp,fun h => (diff h).elim,by simp⟩,by simp [Ends]⟩

theorem freeze_spec (q : Slice P I L l r) (S : A.Sphere face n h f)
    (ω : Numbered A ord) (key : Keys K k)
    (aa : Matches P I k (L.point l) a) (bb : Matches P I k (L.point r) b)
    (seq : Down P (L.point l) I xs) :
    Recorded P L l r K (freeze K ord a b xs).out xs ∧
      (freeze K ord a b xs).work ≤ 1+xs.length*(4*k+14) := by
  induction xs with
  | nil => exact ⟨Recorded.nil _ _ _ _ _,by simp [freeze]⟩
  | cons x xs ih =>
    obtain ⟨ok,fee⟩ := ih seq.tail
    obtain ⟨c,d⟩ := decide_spec q S ω aa bb seq ok
    have m := seq.sub (List.mem_cons_self ..)
    have := aa.cheap x m
    have := bb.cheap x m
    have := (freeze K ord a b xs).out.key_cost (key.size (a x).out.tail)
    have := (freeze K ord a b xs).out.put_cost
      (some (setTag ord (a x).out (b x).out
        (see K (freeze K ord a b xs).out (a x).out.tail).out)) (key.size x)
    refine ⟨ok.put key (List.nodup_cons.mp seq.nd).1 c d,?_⟩
    rw [freeze,Meter.add_work,List.length_cons,Nat.succ_mul xs.length]
    unfold see at *
    omega

end Diameter.Multiple
