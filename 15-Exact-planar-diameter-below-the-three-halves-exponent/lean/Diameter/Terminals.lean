module

public import Diameter.TinyWorld

@[expose] public section

/-!
# Compact numbering of all genuine terminals

For strictly positive input arcs only a loop can have zero cost in
the terminal network. Arbitrary compact order is then sufficient.
-/

namespace Diameter.Tiny

open Planar.QCircuit Planar.Credit

structure Labels (V : Type) where
  n : Nat
  no : V → Nat
  rep : Nat → V

variable {V : Type} {G : Graph V} {xs : List (Data V)} {v k t : Nat}
  {a : World G xs} {b : Labels V}

structure Ranked (xs : List (Data V)) (b : Labels V) : Prop where
  range : ∀ x, terminal xs x → b.no x < b.n
  left : ∀ x, terminal xs x → b.rep (b.no x) = x
  right : ∀ i, i < b.n → terminal xs (b.rep i) ∧ b.no (b.rep i) = i

theorem zero {x y : V} {c : Int} (pos : ∀ x y d, G x y d → 0 < d)
    (p : Walk G x y c) (le : c ≤ 0) : x = y := by
  cases p with
  | nil => rfl
  | step e p =>
    have := pos _ _ _ e
    have := p.nonnegative (fun x y d q => Int.le_of_lt (pos _ _ _ q))
    omega

def quotient (a : World G xs) (z : Ranked xs b) (pos : ∀ x y d, G x y d → 0 < d) :
    Diameter.Quotient a.division b.n where
  label := b.no
  rep := b.rep
  range := z.range
  image := z.right
  zero x y l r eq := by
    have same := (z.left x l).symm.trans ((congrArg b.rep eq).trans (z.left y r))
    rw [same]
    exact .nil _
  ordered x y p := by
    have w : Walk (overlay xs) y x 0 := (a.division.edge_walk p).rev
    obtain ⟨c,q,le⟩ := w.project a.lowers
    have e : y = x := zero pos q le
    rw [e]; exact Nat.le_refl _

def flags (I : Index V v) (xs : List (Data V)) :=
  Scatter.build I id (xs.flatMap Data.ports)

def seen (I : Index V v) (xs : List (Data V)) (x : V) := !((flags I xs).out x).isEmpty

theorem seen_eq (I : Index V v) (x : V) : seen I xs x ↔ terminal xs x := by
  have m (y) : y ∈ (flags I xs).out x ↔ terminal xs y ∧ y = x := by
    rw [flags,Scatter.mem,List.mem_flatMap];rfl
  rw [seen,Bool.not_eq_true',List.isEmpty_eq_false_iff_exists_mem]
  constructor
  · rintro ⟨y,l⟩
    obtain ⟨p,rfl⟩ := (m y).mp l
    exact p
  exact fun p => ⟨_,(m x).mpr ⟨p,rfl⟩⟩

variable [Inhabited V]

def ranks (I : Index V v) (xs : List (Data V)) (cap : v ≤ 2^k) : Meter (Labels V) :=
  let f := flags I xs
  let test x := !(f.out x).isEmpty
  have eq (x : V) : test x ↔ terminal xs x := seen_eq I x
  let t := Enumeration.filtered I test eq cap
  let label (x : V) := if m : test x then (t.out.ix.key ⟨x,(eq x).mp m⟩).val else 0
  let rep (i : Nat) := if h : i < t.out.n then (t.out.ix.val ⟨i,h⟩).val else default
  ⟨⟨t.out.n,label,rep⟩,3*xs.length+3*(xs.flatMap Data.ports).length+f.work+t.work+8⟩

def ranksCost (v k t N : Nat) :=
  3*N+3*(t*N)+Scatter.fee v k (t*N)+Enumeration.fee v k+8

omit [Inhabited V] in
theorem flatBound (small : ∀ d ∈ xs, d.ports.length ≤ t) :
    (xs.flatMap Data.ports).length ≤ t*xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ,Nat.add_comm (t*_)]
    exact Nat.add_le_add (small _ (List.mem_cons_self ..))
      (ih (fun d m => small d (List.mem_cons_of_mem _ m)))

theorem ranks_spec (I : Index V v) (cap : v ≤ 2^k)
    (small : ∀ d ∈ xs, d.ports.length ≤ t) :
    let q := ranks I xs cap
    Ranked xs q.out ∧ q.out.n ≤ v ∧ q.out.n ≤ t*xs.length ∧
      q.work ≤ ranksCost v k t xs.length := by
  let f := flags I xs
  let g := seen I xs
  let T := Enumeration.filtered I g (seen_eq I) cap
  have n : T.out.n = I.count (terminal xs) := T.out.ix.equal (I.subtype _)
  have count := flatBound small
  have l : T.out.n ≤ t*xs.length := by
    rw [n]
    exact Nat.le_trans (I.cover (fun x p => List.mem_flatMap.mpr p)) count
  have c : T.out.n ≤ v := by rw [n];exact I.bound _
  have look (x) (m : terminal xs x) :
      (ranks I xs cap).out.no x = (T.out.ix.key ⟨x,m⟩).val := by
    change (if h : g x then (T.out.ix.key ⟨x,(seen_eq I x).mp h⟩).val else 0) = _
    exact dite_eq_left ((seen_eq I x).mpr m)
  refine ⟨⟨?_,?_,?_⟩,c,l,?_⟩
  · intro x m;rw [look x m]; exact Fin.isLt _
  · intro x m
    rw [look x m]
    change (if h : (T.out.ix.key ⟨x,m⟩).val < T.out.n then
      (T.out.ix.val ⟨_,h⟩).val else default) = _
    rw [dite_eq_left (Fin.isLt _),Fin.eta,T.out.ix.left]
  · intro i lt
    change i < T.out.n at lt
    have e : (ranks I xs cap).out.rep i = (T.out.ix.val ⟨i,lt⟩).val :=
      dite_eq_left lt
    rw [e]
    have p := (T.out.ix.val ⟨i,lt⟩).property
    exact ⟨p,by rw [look _ p,Subtype.eta,T.out.ix.right]⟩
  have fee : f.work ≤ Scatter.fee v k (t*xs.length) := Nat.le_trans (Scatter.cost cap _ _ _)
    (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ count) _) _) _)
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ count) _) fee) (Enumeration.filtered_cost ..)) _

end Diameter.Tiny
