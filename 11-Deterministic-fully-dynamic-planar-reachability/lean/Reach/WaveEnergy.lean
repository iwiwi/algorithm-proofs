module
public import Reach.Buckets

@[expose] public section

/-! Ordered multi-source search with arbitrary propagated labels. A marked tail pays once for its entire adjacency, also when the input has duplicates. -/
namespace Reach.Alg
open Word
variable {I J K X Y Z : Type} {n c d i j k l x y z t : Nat}
namespace Wave
abbrev Arcs := List (Nat × Nat)
abbrev Seeds (X : Type) := List (Nat × X)
abbrev Queue (X : Type) := Tree X × Seeds X
variable {E : Arcs} {q : Queue X} {T : Tree X} {r : Seeds X}

def active (E : Arcs) (T : Tree X) := E.filter (fun z => !(T.get z.1).isSome)

def rank (E : Arcs) (q : Queue X) := q.2.length + 3*(active E q.1).length

def send (l : List Nat) (tag : X) := l.map (fun y => (y,tag))

def offer (D : Tree (List Nat)) (T : Tree X) (z : Nat × X) (r : Seeds X) : Queue X :=
  if (T.get z.1).isSome then (T,r)
  else (T.save z,send (D.bucket z.1) z.2 ++ r)

def pop (E : Arcs) (q : Queue X) : Queue X :=
  match q.2 with
  | [] => q
  | z::r => offer (group E) q.1 z r

def cont (q : Queue X) := !q.2.isEmpty

def fee (E : Arcs) (q : Queue X) :=
  match q.2 with
  | [] => 0
  | z::_ => if (q.1.get z.1).isSome then 0 else ((group E).bucket z.1).length

theorem active_mark (E : Arcs) (T : Tree X) (z : Nat × X)
    (h : (T.get z.1).isSome = false) :
    (active E (T.save z)).length + (outgoing E z.1).length = (active E T).length := by
  induction E with
  | nil => rfl
  | cons e E ih =>
    by_cases k : z.1 = e.1
    · have a : e.1 = z.1 := k.symm
      simp only [active,Tree.save,outgoing,List.filter_cons,a,Tree.get_set,
        Option.isSome_some,h,Bool.not_false,Bool.not_true,decide_eq_true_eq,ite_true,
        Bool.false_eq_true,ite_false,List.map_cons,List.length_cons] at *
      omega
    have a : e.1 ≠ z.1 := Ne.symm k
    simp only [active,Tree.save,outgoing,List.filter_cons,Tree.get_set,ite_eq_right k,
      decide_eq_true_eq,ite_eq_right a] at *
    split <;> simp_all <;> omega

theorem pays (E : Arcs) (q : Queue X) (l : cont q = true) :
    fee E q + rank E (pop E q) < rank E q := by
  obtain ⟨T,_|⟨z,r⟩⟩ := q
  · contradiction
  cases h : (T.get z.1).isSome with
  | true => simp [fee,pop,offer,h,rank]
  | false =>
    have a := active_mark E T z h
    simp [fee,pop,offer,h,rank,send,bucket_group]
    omega

def finish (E : Arcs) (q : Queue X) : Tree X :=
  if _l : cont q then finish E (pop E q) else q.1
termination_by rank E q
decreasing_by exact Nat.lt_of_le_of_lt (Nat.le_add_left ..) (pays E q _l)

def search (E : Arcs) (r : Seeds X) := finish E (.tip,r)

theorem finish_nil (E : Arcs) (T : Tree X) : finish E (T,[]) = T := by
  rw [finish,dite_eq_right (by exact fun h => nomatch h)]

theorem finish_cons (E : Arcs) (T : Tree X) (z : Nat × X) (r : Seeds X) :
    finish E (T,z::r) = finish E (offer (group E) T z r) := by
  rw [finish,dite_eq_left (by rfl)]; rfl

end Wave

end Reach.Alg
