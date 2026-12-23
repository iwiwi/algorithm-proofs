module

public import Diameter.SplitTest

@[expose] public section

namespace Diameter.Multiple

open Planar.QCircuit PathOrder Climb

variable {V D F : Type} {A : Layout V D} {face : D → F}
  {w : D → Int} {order ord : D → Nat} {P : Paths A w order} {I : Instance V D}
  {n h f m l r i k : Nat} {L : A.Listing face m} {K : V → Nat}
  {x y z : V} {e g : Arc V D} {p : Slot V D}

theorem Slice.tagged [DecidableEq D] (q : Slice P I L l r) (S : A.Sphere face n h f)
    (ω : Numbered A ord) (u : e ∈ I.arcs) (mem : e.tail ∈ I.nodes)
    (a : Chosen P (L.point l) x e) (b : Chosen P (L.point r) x e)
    (ok : Correct P L l r e.tail p) : Correct P L l r x (tag ord e p) := by
  refine ⟨a.final,b.final,fun _ => rfl,fun _ z c d => ?_,?_⟩
  · simpa [tag] using q.turn S ω mem a b ok c d
  intro t eq i il ir
  simp only [tag] at eq
  split at eq
  next step =>
    have pick := a.final.symm.trans b.final
    have forward := (q.turn S ω mem a b ok .self .self).mp step
    have inside : x ∈ I.nodes := a.here ▸ q.simple.here _ u
    have shared := q.middle S inside pick forward il ir
    have now := (q.simple.chosen (q.live i il ir) u
      (by rw [a.here,a.final,shared])).2
    rw [a.here] at now
    rw [← Option.some.inj eq,attach]
    split
    · exact now.toFollows
    next q eq => exact Follows.extend (ok.chosen q eq i il ir) now.toFollows
  contradiction

abbrev Table (V D : Type) := Trie (Option (Slot V D))

def see (K : V → Nat) (T : Table V D) (x : V) := T.key (K x)

def Open (K : V → Nat) (T : Table V D) (x : V) :=
  ∃ p, (see K T x).out = some p ∧ p.stem = none

def Ends (K : V → Nat) (T : Table V D) (p : Slot V D) :=
  ∀ t, p.stem = some t → Open K T t.tail

structure Recorded (P : Paths A w order) (L : A.Listing face m) (l r : Nat)
    (K : V → Nat) (T : Table V D) (xs : List V) : Prop where
  stored : ∀ x ∈ xs, ∃ p, (see K T x).out = some p ∧ Correct P L l r x p ∧ Ends K T p
  empty : ∀ x, x ∉ xs → (see K T x).out = none

variable {T : Table V D} {xs : List V}

open scoped Classical in
theorem see_put (key : Keys K k) (x y : V) (a : Option (Slot V D)) (T : Table V D) :
    (see K (T.put (K x) a).out y).out = if y = x then a else (see K T y).out := by
  have iff : K y = K x ↔ y = x := ⟨key.one y x,congrArg K⟩
  simp only [see,Trie.key_put,iff]

theorem Recorded.nil (P : Paths A w order) (L : A.Listing face m) (l r : Nat) (K : V → Nat) :
    Recorded P L l r K .empty [] := by
  refine ⟨by simp,fun x _ => ?_⟩
  rw [see,Trie.key_empty]
  rfl

theorem Recorded.mem (ok : Recorded P L l r K T xs) (hit : (see K T x).out = some p) :
    x ∈ xs := by
  apply Classical.byContradiction
  intro no
  rw [ok.empty _ no] at hit
  contradiction

theorem Recorded.put (key : Keys K k) (ok : Recorded P L l r K T xs) (ne : x ∉ xs)
    (current : Correct P L l r x p) (finished : Ends K T p) :
    Recorded P L l r K (T.put (K x) (some p)).out (x::xs) := by
  have stable {a : Slot V D} (done : Ends K T a) :
      Ends K (T.put (K x) (some p)).out a := by
    intro t eq
    obtain ⟨u,hit,b⟩ := done t eq
    have diff : t.tail ≠ x := fun h => ne (h ▸ ok.mem hit)
    exact ⟨u,by rw [see_put key,ite_eq_right diff,hit],b⟩
  constructor
  · intro y member
    rw [see_put key]
    split
    next e => subst y; exact ⟨p,rfl,current,stable finished⟩
    next e =>
      obtain ⟨a,b,c,d⟩ := ok.stored y ((List.mem_cons.mp member).resolve_left e)
      exact ⟨a,b,c,stable d⟩
  intro y no
  rw [see_put key,ite_eq_right (fun e => no (List.mem_cons.mpr (.inl e)))]
  exact ok.empty y (fun h => no (.tail _ h))

theorem Ends.attach [DecidableEq D] {e : Arc V D} (hit : (see K T e.tail).out = some p)
    (done : Ends K T p) : Ends K T (tag ord e p) := by
  intro a h
  simp only [tag] at h
  split at h
  · rw [← Option.some.inj h,Multiple.attach]
    split
    next eq => exact ⟨p,hit,eq⟩
    next t eq => exact done t eq
  contradiction

end Diameter.Multiple
