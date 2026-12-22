module
public import Reach.Clusters

@[expose] public section

/-! Both orientations have independent Boolean flags on the simple
support. The two spokes in each band are enabled in both directions. -/
namespace Reach.Thirds
open Flux Tape Signs Contours
variable {V E : Type} {p : Ends V E} {q : Ends Nat E} {dir : Signal (Dart E)}

def graphOf (p : Ends V E) (dir : Signal (Dart E)) : Rel V :=
  fun x y => ∃ z, dir z = true ∧ site p z = x ∧ site p (twin z) = y
def enable (dir : Signal (Dart E)) : Signal (Dart (Rail E))
  | (.inl _,_) => true
  | (.inr e,b) => dir (e,b)

def atEdge (q : Ends Nat E) (dir : Signal (Dart E)) (e : E) : Rel Nat :=
  fun x y => ∃ b, dir (e,b) = true ∧ site q (e,b) = x ∧ site q (twin (e,b)) = y
def listing (q : Ends Nat E) (dir : Signal (Dart E)) (e : E) : List Arc :=
  (if dir (e,false) then [((q e).1,(q e).2,false)] else []) ++
  (if dir (e,true) then [((q e).2,(q e).1,false)] else [])

theorem directed (q : Ends Nat E) (dir : Signal (Dart E)) : Oriented q (atEdge q dir) := by
  rintro e _ _ ⟨b,_,rfl,rfl⟩
  exact Tape.ends q (e,b)

theorem by_list (q : Ends Nat E) (dir : Signal (Dart E)) (e : E) :
    plain (graph (listing q dir e)) = atEdge q dir e := by
  funext x y
  apply propext
  rw [Sparse.proj]
  constructor
  · rintro ⟨z,m⟩
    rcases List.mem_append.mp m with f|f
    · split at f
      · rename_i t; simp at f; exact ⟨false,t,f.1.symm,f.2.1.symm⟩
      · contradiction
    · split at f
      · rename_i t; simp at f; exact ⟨true,t,f.1.symm,f.2.1.symm⟩
      · contradiction
  · rintro ⟨b,t,rfl,rfl⟩
    refine ⟨false,List.mem_append.mpr ?_⟩
    cases b
    · exact .inl (by rw [ite_eq_left t]; exact .head _)
    · exact .inr (by rw [ite_eq_left t]; exact .head _)

def source (q : Ends Nat E) (dir : Signal (Dart E)) : Sources q (atEdge q dir) where
  arcs := listing q dir
  pair := by intro e; unfold listing; split <;> split <;> simp
  relation := by_list _ _
  direction := directed _ _

theorem graph_join (q : Ends Nat E) (dir : Signal (Dart E)) :
    join (atEdge q dir) = graphOf q dir := by
  funext x y
  apply propext
  exact ⟨fun ⟨e,b,h⟩ => ⟨(e,b),h⟩,fun ⟨⟨e,b⟩,h⟩ => ⟨e,b,h⟩⟩

theorem split_edges (p : Ends V E) (dir : Signal (Dart E)) :
    Expansion (graphOf p dir) (graphOf (ends p) (enable dir))
      Sum.inl (owner p) := by
  apply Reach.spokes (fun _ => rfl)
  · rintro (x|z)
    · exact ⟨.nil,.nil⟩
    · exact ⟨.edge ⟨outer z,rfl,rfl,rfl⟩,.edge ⟨back z,rfl,rfl,rfl⟩⟩
  · rintro _ _ ⟨x,h,rfl,rfl⟩ _
    exact ⟨.inr x,.inr (twin x),rfl,rfl,inner x,h,site_inner p x,site_inner p (twin x)⟩
  · rintro _ _ ⟨z,h,rfl,rfl⟩
    obtain ⟨x,u⟩ := slots z
    rcases u with rfl|rfl|rfl
    · exact .inl rfl
    · exact .inl rfl
    · right
      change graphOf _ _ _ (owner _ (site _ (inner (twin x))))
      rw [site_inner,site_inner]
      exact ⟨x,h,rfl,rfl⟩

theorem inject_model {j : V → Nat} {home : Nat → V} (inv : ∀ x, home (j x) = x)
    (p : Ends V E) (dir : Signal (Dart E)) :
    Expansion (graphOf p dir) (graphOf (relabel p j) dir) j home := by
  refine ⟨inv,?_,?_⟩
  · rintro _ _ ⟨x,t,rfl,rfl⟩ _
    exact .edge ⟨x,t,relabeled _ _ _,relabeled _ _ _⟩
  · rintro _ _ ⟨x,t,rfl,rfl⟩
    rw [relabeled,relabeled,inv,inv]
    exact .edge ⟨x,t,rfl,rfl⟩

end Reach.Thirds
