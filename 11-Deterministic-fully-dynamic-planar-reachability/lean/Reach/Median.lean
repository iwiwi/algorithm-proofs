module
public import Reach.CutZone

@[expose] public section

/-! Lexicographic tree median. At a two-exit zone first minimize
distance to the two attachment vertices. Break ties (or simply choose
in a zero- or one-exit zone) by distance to all vertices. -/
namespace Reach.Centre
open Flux Tape Thirds Decrement Boundary
variable {V E : Type} {p : Ends V E} {t : PredV E} {U : List V} {X L : List E}
    {a : Signal V} {v w : V} {e : E}

def mass (U : List V) (a : Signal V) := (U.filter a).length

def Balanced (p : Ends V E) (t : PredV E) (U : List V) (a : Signal V) (X : List E)
    (v : V) (n k : Nat) :=
  ∀ w e, Arm p t a v w e →
    (fringe p t a e v X).length ≤ 1 ∧
    (2*mass U (branch p t a e v) ≤ n ∨
      (k = 2 ∧ (fringe p t a e v X).length = 0))

theorem lex (a : Signal V) (non : ∃ x, a x = true) (f g : V → Nat) :
    ∃ v, a v = true ∧ ∀ w, a w = true → f v ≤ f w ∧ (f v = f w → g v ≤ g w) := by
  obtain ⟨x,u⟩ := non
  let P := fun d => ∃ y, a y = true ∧ f y = d
  obtain ⟨m,⟨y,q,rfl⟩,least⟩ := Gap.min_witness P _ ⟨x,u,rfl⟩
  let Q := fun d => ∃ z, a z = true ∧ f z = f y ∧ g z = d
  obtain ⟨n,⟨z,r,s,rfl⟩,next⟩ := Gap.min_witness Q _ ⟨y,q,rfl,rfl⟩
  refine ⟨z,r,fun w h => ⟨?_,fun e => ?_⟩⟩
  · rw [s]; exact least _ ⟨w,h,rfl⟩
  · exact next _ ⟨w,h,e.symm.trans s,rfl⟩

theorem filter_branch (p : Ends V E) (t : PredV E) (v : V) (e : E) (U : List V)
    (a : Signal V) : (U.filter a).filter (far p t e v) = U.filter (branch p t a e v) := by
  rw [List.filter_filter]
  exact List.filter_congr (fun x _ => Bool.and_comm _ _)

theorem transition (a : Acyclic p t) {b : Signal V} (h : Arm p t b v w e)
    (nd : L.Nodup) (m : e ∈ L) (U : List V)
    (le : cost p t L (U.filter b) v ≤ cost p t L (U.filter b) w) :
    2*mass U (branch p t b e v) ≤ mass U b := by
  have d := delta_cost a h.tree h.edge nd m (U.filter b)
  rw [filter_branch] at d
  unfold mass
  omega

variable [DecidableEq V]
theorem median (s : Data p t U L) (z : Zone p t a X) (small : X.length ≤ 2) :
    ∃ v, a v = true ∧ Balanced p t U a X v (mass U a) X.length := by
  let B := if X.length = 2 then X.map (gate p a) else []
  obtain ⟨v,m,ex⟩ := lex a z.someVertex (cost p t L B) (cost p t L (U.filter a))
  refine ⟨v,m,fun w e h => ?_⟩
  obtain ⟨least,tie⟩ := ex w h.stop
  have le := s.contains _ h.tree
  have half := transition s.forest h s.labels le U
  by_cases two : X.length = 2
  · have d := delta_cost s.forest h.tree h.edge s.labels le B
    have q : B = X.map (gate p a) := ite_eq_left two
    rw [q,List.filter_map,List.length_map,List.length_map,← q,two] at d
    change cost p t L B w + 2*(fringe p t a e v X).length = cost p t L B v + 2 at d
    refine ⟨by omega,?_⟩
    by_cases hit : (fringe p t a e v X).length = 0
    · exact .inr ⟨two,hit⟩
    · exact .inl (half (tie (by omega)))
  · have q : B = [] := ite_eq_right two
    have f : (fringe p t a e v X).length ≤ X.length := List.length_filter_le _ _
    exact ⟨by omega,.inl (half (tie (by rw [q]; rfl)))⟩

end Reach.Centre
