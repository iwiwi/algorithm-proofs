module
public import Reach.Contracted

@[expose] public section

/-! One matching step removes exactly the chosen edge labels. -/
namespace Reach.Pairs
open Flux Decrement
variable {V E : Type} {p : Ends V E} {t m n : PredV E} {d : V → Nat}
    {U : List V} {L : List E} {x y z : V} {e f : E}

open Thirds Tape Boundary Centre
variable [DecidableEq V] {B C D : V → VertexTree V} {a b : Signal V}
  {i j k : Nat}

structure Pool (p : Ends V E) (L : List E) (U : List V) : Prop where
  all : Universe U
  once : L.Nodup
  tree : Acyclic p (member L)
  sub : Cubic p L

theorem loss (s : Parts p L B k) (a : selection p L B m)
    (h : e ∈ live p L (contract p B m)) : e ∈ live p L B ∧ ¬ m e := by
  obtain ⟨l,g⟩ := in_live.mp h
  have ne := mt (made s a).eq.mpr g
  refine ⟨in_live.mpr ⟨l,fun u => ne (constant a (s.eq.mp u))⟩,fun u => ne ?_⟩
  exact (joined a u (.inl rfl)).trans (joined a u (.inr rfl)).symm

omit [DecidableEq V] in
theorem no_parallel (ac : Acyclic p t) (l : t e) (m : t f)
    (h : meets p f (p e).1) (g : meets p f (p e).2) : e = f := by
  apply Classical.byContradiction
  intro ne
  apply ac e l
  by_cases a : (p e).1 = (p e).2
  · rw [a]; exact .nil
  refine .edge ⟨f,⟨m,Ne.symm ne⟩,?_⟩
  unfold meets at h g
  unfold joins
  grind

theorem survives (s : Parts p L B k) (a : selection p L B m)
    (ac : Acyclic p (member L)) :
    e ∈ live p L (contract p B m) ↔ e ∈ live p L B ∧ ¬ m e := by
  refine ⟨loss s a,?_⟩
  rintro ⟨l,r⟩
  refine in_live.mpr ⟨(in_live.mp l).1,?_⟩
  intro o
  have h := (made s a).mark.mpr o
  unfold cell at h
  rcases choices a (p e).1 with ⟨_,g⟩|⟨f,q,u,g⟩ <;> rw [g] at h
  · exact (in_live.mp l).2 (s.mark.mp h)
  have eq := no_parallel (s.projected ac) l (a.good _ q).1 u ((all_hits s).mp h)
  exact r (eq.symm ▸ q)

theorem one_step (P : Pool p L U) (s : Parts p L B k) (a : full p L B m) :
    30*(live p L (contract p B m)).length ≤ 29*(live p L B).length := by
  classical
  let M := (live p L B).filter (fun e => decide (m e))
  have chosen (e) : e ∈ M ↔ m e :=
    ⟨fun q => of_decide_eq_true (List.mem_filter.mp q).2,
     fun q => List.mem_filter.mpr ⟨(a.good _ q).1,decide_eq_true q⟩⟩
  have bound := a.shrink P.all (live_nd P.once) (s.projected P.tree) (s.cubic P.once P.sub)
    (k:= M.length) ⟨M,Nat.le_refl _,fun _ h => (chosen _).mpr h⟩
  have nd : (M ++ live p L (contract p B m)).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨(live_nd P.once).filter _,live_nd P.once,?_⟩
    rintro e h _ g rfl
    exact (loss s a.toMatching g).2 ((chosen _).mp h)
  have sub : M ++ live p L (contract p B m) ⊆ live p L B := by
    intro e h
    rcases List.mem_append.mp h with l|r
    · exact (List.mem_filter.mp l).1
    exact (loss s a.toMatching r).1
  have total := Same.smaller nd sub
  rw [List.length_append] at total
  omega

end Reach.Pairs
