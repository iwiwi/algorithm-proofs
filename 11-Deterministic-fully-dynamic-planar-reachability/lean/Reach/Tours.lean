module
public import Reach.Hub

@[expose] public section

/-! Read two lifted marked tours. The first one starts at sheet zero,
with each marked point also on sheet zero, and ends at the opposite
sheet of its starting vertex. -/
namespace Reach.Words
open Flux Signs Extract Gap
variable {V E : Type} {p : Ends V E} {L A B : List E} {W : List (List E)}
    {G : Net V} {S : PredV V} {x y : V} {pos : Nat → V} {n : Nat}
    {u v : List (Sheet E)} {s : Signal E}

def halfStops (pos : Nat → V) (n : Nat) (b : Bool) :=
  stops (fun i => (pos i,b)) n

theorem tours (pos : Nat → V) (n : Nat) (b : Bool) :
    stops (turn pos n b) (2*n) = halfStops pos n b ++ halfStops pos n (!b) := by
  apply List.ext_getElem
  · simp [stops,halfStops]; omega
  intro i m k
  by_cases e : i < n
  · rw [List.getElem_append_left (by simpa [stops,halfStops] using e)]
    simp [halfStops,stops,turn,e]
  · rw [List.getElem_append_right (by simpa [stops,halfStops] using Nat.le_of_not_gt e)]
    simp [halfStops,stops,turn,e]

def Normal (p : Ends V E) (s : Signal E) (u : List (Sheet E))
    (pos : Nat → V) (n : Nat) (x : V) :=
  Trip (lift p s) (x,false) (x,true) u (halfStops pos n false)

theorem normal_around (g : Normal p s u pos n x) : around p s (forget u) u :=
  ⟨rfl,x,false,g.walk⟩

theorem turn_back (g : Normal p s u pos n x) :
    Trip (lift p s) (x,true) (x,false) (other u) (halfStops pos n true) := by
  have k := g.rename (lift p s) Signs.flip Signs.flip (fun _ _ _ => reflect_join p s)
  unfold halfStops stops at *
  rw [List.map_map] at k
  exact k

theorem normal_full (g : Normal p s u pos n x) :
    Trip (lift p s) (x,false) (x,false) (u++other u) (stops (turn pos n false) (2*n)) := by
  rw [tours]
  exact g.follow (turn_back g)

theorem normal_reverse (g : Normal p s u pos n x) :
    Trip (lift p s) (x,true) (x,true) (other u++u) (stops (turn pos n true) (2*n)) := by
  rw [tours]
  exact (turn_back g).follow g

theorem on_either {b : Bool} (i : Nat) (k : i < n) :
    (pos i,b) ∈ stops (turn pos n false) (2*n) := by
  rw [tours]
  cases b
  · exact List.mem_append.mpr (.inl (stops_member (fun j => (pos j,false)) k))
  · exact List.mem_append.mpr (.inr (stops_member (fun j => (pos j,true)) k))

theorem center_rotate (h : Map p L (A::B::W)) {B' : List E}
    (eq : B.Perm B') (q : Walk p y y B') :
    Map p L (A::B'::W) := by
  refine ⟨?_,?_,?_⟩
  · exact ((eq.symm.append_right _).append_left _).trans h.twice
  · intro w m
    rcases List.mem_cons.mp m with rfl | m
    · exact h.closed _ (.head _)
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨_,q⟩
    · exact h.closed _ (.tail _ (.tail _ m))
  · intro r z
    apply h.switches
    intro w m
    rcases List.mem_cons.mp m with rfl | m
    · exact z _ (.head _)
    rcases List.mem_cons.mp m with rfl | m
    · rw [perm eq]; exact z _ (.tail _ (.head _))
    · exact z _ (.tail _ (.tail _ m))

theorem normal_plain (g : Normal p s u pos n x) :
    Trip p x x (forget u) (stops pos n) := by
  have h (e : Sheet E) (a b : Sheet V) (j : joins (lift p s) e a b) :
      joins p e.1 a.1 b.1 := by
    have k : p e.1 = ((lift p s e).1.1,(lift p s e).2.1) := rfl
    rcases j with l|l
    · exact .inl (by simpa only [l] using k)
    · exact .inr (by simpa only [l] using k)
  have t := g.rename p Prod.fst Prod.fst h
  unfold halfStops stops at *
  rw [List.map_map] at t
  exact t

variable [DecidableEq E]

theorem lifted_face {q : Nat → V} {k : Nat}
    (g : Map p L (forget u :: forget v :: W)) (nd : L.Nodup)
    (odd : branch s (forget u) (forget v) W) (arcs : Respects G L p s)
    (first : Normal p s u q k x) (last : Normal p s v pos n y)
    (started : ∃ a, S a) (terms : ∀ a, S a → ∃ i, i < k ∧ q i = a) :
    Facial (plain G) pos n ∧ Facial G (fun i => (pos i,false)) n ∧ HubFace G S pos n := by
  obtain ⟨Z,t⟩ := cover g odd (normal_around first) (normal_around last)
  have live := unique nd
  have old : InGraph (plain G) p L := fun _ _ e => physical arcs e
  have h := lift_graph arcs
  have a := normal_full first
  have b := normal_full last
  have c := normal_reverse last
  have sub : (halfStops pos n false).Sublist (stops (turn pos n false) (2*n)) := by
    rw [tours]; exact List.sublist_append_left _ _
  have present : v ++ other v ∈ doubleFaces u v Z := .tail _ (.head _)
  refine ⟨face g nd old (.tail _ (.head _)) (rim (normal_plain last)),
    face t live h present (rim (pos := fun i => (pos i,false)) (b.restrict sub)),?_⟩
  obtain ⟨a0,m0⟩ := started
  have someStart : ∃ z, liftSet S z := ⟨(a0,false),m0⟩
  have atStops : ∀ z, liftSet S z → z ∈ stops (turn q k false) (2*k) := by
    rintro ⟨z,d⟩ r
    obtain ⟨i,l,rfl⟩ := terms z r
    exact on_either _ l
  rintro (_|_)
  · exact hub_facial t live h a b someStart atStops
  · exact hub_facial (center_rotate t List.perm_append_comm c.walk) live h a c someStart atStops

end Reach.Words
