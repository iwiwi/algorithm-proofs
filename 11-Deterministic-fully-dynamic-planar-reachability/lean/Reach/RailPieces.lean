module
public import Reach.RailPortion

@[expose] public section

/-! The three candidate rows carry precisely the graph-theoretic predicate for the parent's explicit arcs. -/
namespace Reach.Rails
open Alg Flux Tape Thirds Bracket
variable {V E F X : Type} {p : Ends V E} {d : Ends F E} {r : Dart E → Dart E}
  {u : E → Nat} {v : V → Nat} {j : Dart E → Nat} {L H : List E} {U : List V} {W : List F}
  {N M : Tree Nat} {S : Foil.Sheet} {T : Foil.Tags} {a : Signal V} {x y z : V}
  {e : E} {w : Dart E} {i k n b : Nat}

def pieces (N M : Tree Nat) (leaf : Bool) (t : Foil.Row) : Bay.Sheet :=
  if leaf then [leave t,returnTo t] else
    if matchAt N t && !matchAt M t then [cross t true] else []
def strips (N M leaf) (R : Foil.Sheet) := R.flatMap (pieces N M leaf)
def here (S T k) := layer S T k
def prev (S T k) := layer S T (k-1)
def localRows (S T k i) := groupOf S (here S T k) i
def own (S T k i) := strips (here S T k) (prev S T k) (decide (k=0)) (localRows S T k i)
def page (S T k i) := sheet S (here S T k) i

theorem in_pieces {t : Foil.Row} {b : Bool} {a : Bay.Row} :
    a ∈ pieces N M b t ↔ (b = true ∧ (leave t = a ∨ returnTo t = a)) ∨
      (b = false ∧ matchAt N t = true ∧ matchAt M t = false ∧ cross t true = a) := by
  cases b <;> cases m : matchAt N t <;> cases n : matchAt M t <;> simp [pieces,m,n,eq_comm]

theorem match_form (w : Dart E) :
    matchAt N (Foil.form p r u v j w) = true ↔
      partId v N (site p w) = partId v N (site p (twin w)) := decide_eq_true_iff

variable [DecidableEq V] [DecidableEq F]
namespace Base
variable (g : Base p d r u v j S T L H U W)
include g

theorem own_spec (z : Bay.Row) :
    z ∈ own S T k i ↔ ∃ x, extra p v j S T k i x.1 ∧
      row p r u v j (cell v S T k i) x = z := by
  rw [own,strips,List.mem_flatMap]
  constructor
  · rintro ⟨t,m,e⟩
    obtain ⟨w,q,rfl⟩ := (grouped g.tower.table _ _ _).mp m
    obtain ⟨a,b,c⟩ := forms g.tower.table.vertex g.tower.table.name r u q
    rcases in_pieces.mp e with ⟨l,d|d⟩|⟨l,d,h,e⟩
    · exact ⟨outer w,g.extra_spoke.mpr ⟨of_decide_eq_true l,q⟩,a.symm.trans d⟩
    · exact ⟨back w,g.extra_spoke.mpr ⟨of_decide_eq_true l,q⟩,b.symm.trans d⟩
    rw [d] at c
    exact ⟨Thirds.inner w,(g.extra_link w).mpr ⟨of_decide_eq_false l,q,
      ((match_form w).mp d).symm.trans q,
      fun t => Bool.noConfusion (h.symm.trans ((match_form w).mpr t))⟩,c.symm.trans e⟩
  rintro ⟨x,l,rfl⟩
  obtain ⟨w,d⟩ := slots x
  have s (t : idAt v S T k (site p w) = i) :
      Foil.form p r u v j w ∈ localRows S T k i :=
    (grouped g.tower.table _ _ _).mpr ⟨w,t,rfl⟩
  rcases d with rfl|rfl|rfl
  · obtain ⟨e,t⟩ := g.extra_spoke.mp l
    exact ⟨_,s t,in_pieces.mpr (.inl ⟨decide_eq_true e,.inl
      (forms g.tower.table.vertex g.tower.table.name r u (N:=here S T k) (w:=w) t).1⟩)⟩
  · obtain ⟨e,t⟩ := g.extra_spoke.mp l
    exact ⟨_,s t,in_pieces.mpr (.inl ⟨decide_eq_true e,.inr
      (forms g.tower.table.vertex g.tower.table.name r u (N:=here S T k) (w:=w) t).2.1⟩)⟩
  obtain ⟨n,a,b,t⟩ := (g.extra_link w).mp l
  have h := (forms g.tower.table.vertex g.tower.table.name r u (N:=here S T k) (w:=w) a).2.2
  have yes : matchAt (here S T k) (Foil.form p r u v j w) = true :=
    (match_form w).mpr (a.trans b.symm)
  rw [yes] at h
  exact ⟨_,s a,in_pieces.mpr (.inr ⟨decide_eq_false n,yes,
    Bool.eq_false_iff.mpr (fun e => t ((match_form w).mp e)),h⟩)⟩
end Base

end Reach.Rails
