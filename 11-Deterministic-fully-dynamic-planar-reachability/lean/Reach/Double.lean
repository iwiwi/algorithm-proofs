module
public import Reach.Unbranched

@[expose] public section

/-! The two exceptional faces suffice. A symmetric assignment after
switching has potential in the lift even if its two base parities are odd. -/
namespace Reach.Words
open Flux Signs
variable {V E : Type} {p : Ends V E} {L x y : List E} {s : Signal E}
    {W : List (List E)} {u v : List (Sheet E)} {A : List (List (Sheet E))}

def doubleFaces (u v : List (Sheet E)) (A : List (List (Sheet E))) :=
  (u++other u) :: (v++other v) :: paired A

def branch (s : Signal E) (x y : List E) (W : List (List E)) :=
  parity x s = true ∧ parity y s = true ∧ flat W s

theorem double_count (g : Map p L (forget u :: forget v :: A.map forget)) :
    (doubleFaces u v A).flatten.Perm (two L++two L) := by
  have h := (together u).append ((together v).append (pairs_twice A))
  have k : (two (forget u) ++ (two (forget v) ++ two (A.map forget).flatten)).Perm
      (two L++two L) := by
    have e := g.twice.flatMap_right (fun a => [(a,false),(a,true)])
    simpa only [List.flatten_cons,List.flatMap_append,two] using e
  exact h.trans k

theorem double_trace {t : Signal (Sheet E)} (h : flat (doubleFaces u v A) t) :
    flat (forget u :: forget v :: A.map forget) (trace t) := by
  intro z m
  rcases List.mem_cons.mp m with rfl|m
  · rw [trace_word,← append]
    exact h _ (.head _)
  rcases List.mem_cons.mp m with rfl|m
  · rw [trace_word,← append]
    exact h _ (.tail _ (.head _))
  · exact down (A := A) (fun w k => h _ (.tail _ (.tail _ k))) _ m

def lifted_color (c : Signal V) (a : Bool) : Signal (Sheet V) :=
  fun k => c k.1 ^^ (a && k.2)

theorem voltage_change (p : Ends V E) (s : Signal E) (c : Signal V)
    (e : E) (i a : Bool) :
    delta (lift p s) (lifted_color c a) (e,i) = (delta p c e ^^ (a && s e)) := by
  cases a <;> cases i <;> simp [delta,lift,lifted_color]

theorem close_last {r : Signal E} (g : Map p L (x::y::W)) (b : branch s x y W)
    (rest : flat W r) :
    ∃ c, ∀ k, k ∈ two L → same r k = delta (lift p s) c k := by
  have eq : parity x r = parity y r := by
    have z := twice_even g.twice r
    simp only [List.flatten_cons,append,joined rest,Bool.xor_false] at z
    simpa using z
  let w := if parity x r then plus r s else r
  have all : flat (x::y::W) w := by
    intro z m
    unfold w
    rcases List.mem_cons.mp m with rfl|m
    · cases h : parity z r <;> simp [linear,h,b.1]
    rcases List.mem_cons.mp m with rfl|m
    · cases h : parity x r <;> simp [linear,← eq,h,b.2.1]
    · split <;> simp [linear,rest _ m,b.2.2 _ m]
  obtain ⟨c,h⟩ := g.switches _ all
  refine ⟨lifted_color c (parity x r),?_⟩
  rintro ⟨e,i⟩ m
  rw [voltage_change,← h e (doubled.mp m)]
  cases q : parity x r <;> simp [w,q,plus,same]

theorem double_map (g : Map p L (forget u :: forget v :: A.map forget))
    (b : branch s (forget u) (forget v) (A.map forget))
    (loops : looped (lift p s) (doubleFaces u v A)) :
    Map (lift p s) (two L) (doubleFaces u v A) := by
  have twice := double_count g
  refine ⟨twice,loops,?_⟩
  intro t balanced
  obtain ⟨c,sub⟩ := g.switches _ (double_trace balanced)
  obtain ⟨r,k⟩ := unmix c sub s
  have common := flat_local twice (flat_switch loops balanced (oneSheet c)) k
  have rest : flat (A.map forget) r :=
    pull (fun _ e => common _ (.tail _ (.tail _ e)))
  obtain ⟨z,h⟩ := close_last g b rest
  exact remix s k h

def around (p : Ends V E) (s : Signal E) (x : List E) (u : List (Sheet E)) :=
  forget u = x ∧ ∃ v i, Walk (lift p s) (v,i) (v,!i) u

theorem one_loop (h : around p s x u) : ∃ z, Walk (lift p s) z z (u++other u) := by
  obtain ⟨_,v,i,w⟩ := h
  have r := reflect w
  simp only [Signs.flip,Bool.not_not] at r
  exact ⟨_,compose w r⟩

theorem cover (g : Map p L (x::y::W)) (b : branch s x y W)
    (a : around p s x u) (d : around p s y v) :
    ∃ A, Map (lift p s) (two L) (doubleFaces u v A) := by
  obtain ⟨A,eq,k⟩ := pairs_exist
    (p := p) (fun z m => g.closed _ (.tail _ (.tail _ m))) b.2.2
  refine ⟨A,double_map (by rw [eq,a.1,d.1]; exact g) (by rw [eq,a.1,d.1]; exact b) ?_⟩
  intro z m
  rcases List.mem_cons.mp m with rfl|m
  · exact one_loop a
  rcases List.mem_cons.mp m with rfl|m
  · exact one_loop d
  · exact k _ m

end Reach.Words
