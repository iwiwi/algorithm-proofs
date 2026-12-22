module
public import Reach.RailEdit

@[expose] public section

/-! Discovering heavy classes without scanning unaffected vertices. Journal counts use one grouped table per level. -/
namespace Reach.Rails
open Alg Bracket
noncomputable section
variable {S : Foil.Sheet} {T : Foil.Tags} {k i m n R h a b : Nat} {f : Flux.Signal Nat}
variable {B : List Nat} {x y z : Nat}

def visits (S T k) (B : List Nat) :=
  B.map fun x => (atId (here S T k) x,x)
def crowded (S T k B b) := (keys (visits S T k B)).filter (fun i => decide (b+1 ≤ hits S T k i B))
def heavy (S T a b k B) := uniques (large S T a k ++ crowded S T k B b)
def limit (S R a b) (B : List Nat) := available S R / (a+1) + B.length / (b+1)

theorem visits_length (S T k B) : (visits S T k B).length = B.length := List.length_map _
theorem hit_width (S T k B) : (fun i => hits S T k i B) = widths (visits S T k B) := by
  funext i
  simp [widths,bucket_group,outgoing,visits,hits,members,List.filter_map,Function.comp_def]
  rfl

theorem visit_key :
    i ∈ keys (visits S T k B) ↔ i ∈ impact S T k B := by
  rw [mem_keys,impact,List.mem_map,visits]
  simp only [List.mem_map,Prod.mk.injEq]; grind

theorem crowd_spec : i ∈ crowded S T k B b ↔ b < hits S T k i B := by
  rw [crowded,List.mem_filter,decide_eq_true_eq,visit_key]
  refine ⟨And.right,fun l => ⟨?_,l⟩⟩
  have e : 0 < (members S T k i B).length := Nat.lt_of_le_of_lt (Nat.zero_le _) l
  obtain ⟨x,m⟩ := List.exists_mem_of_length_pos e
  exact List.mem_map.mpr ⟨x,mem_iff.mp m⟩

theorem crowd_limit (S T k B b) : (crowded S T k B b).length ≤ B.length/(b+1) := by
  apply (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr
  rw [Nat.mul_comm]
  apply Nat.le_trans (lower_sum (q:=fun i => hits S T k i B) (fun _ h => crowd_spec.mp h))
  rw [hit_width,←visits_length S T k B]
  exact widths_total _ ((unique_nodup _).filter _)

theorem Ready.heavy_le (q : Ready S T R) (a b k B) :
    (heavy S T a b k B).length ≤ limit S R a b B := by
  refine Nat.le_trans (unique_le _) ?_
  rw [List.length_append]
  exact Nat.add_le_add (q.large_le _ _) (crowd_limit ..)

theorem Ready.heavy_iff (q : Ready S T R) (l : Legal S T B) (k) :
    i ∈ heavy S T a b (k+1) B ↔ present S T (k+1) i ∧ ¬ light S T B a b (k+1) i := by
  rw [heavy,unique_mem,List.mem_append,large_spec]
  constructor
  · rintro (⟨u,m⟩|z)
    · exact ⟨u,fun t => Nat.not_lt_of_ge t.1 m⟩
    exact ⟨q.impact_live l (visit_key.mp (List.mem_filter.mp z).1),fun t =>
      Nat.not_lt_of_ge (t.2.resolve_left (by omega)) (crowd_spec.mp z)⟩
  rw [crowd_spec,light]
  rintro ⟨m,h⟩; by_cases g : mass S T (k+1) i ≤ a
  · right; exact Nat.lt_of_not_ge (fun e => h ⟨g,.inr e⟩)
  exact .inl ⟨m,Nat.lt_of_not_ge g⟩

end
end Reach.Rails
