module
public import Reach.AtStar

@[expose] public section

/-! Expansion of a dirty set and its intervening constant-turn
regions. Only intersections with the new scope need counterparts. -/
namespace Reach.Thirds
open Flux Tape
variable {V Y E J : Type} {p : Ends V E} {q : Ends Y J}
    {r : Dart E → Dart E} {s : Dart J → Dart J} {M : Signal (Dart E)} {N : Signal (Dart J)}
    {j : Point V E → Nat} {k : Point Y J → Nat} {u : E → J}
    {v : V} {w : Y} {b : Bool} {x : Dart E}

variable {D : PredV V} {C : PredV Nat} {scope area0 : Signal Nat} {a : Signal V}

def incidentNames (p : Ends V E) (j : Point V E → Nat) (v : V) (l : Nat) :=
  ∃ x, owner p x = v ∧ j x = l

def marks (p : Ends V E) (j : Point V E → Nat) (D : PredV V) (l : Nat) :=
  ∃ x, D (owner p x) ∧ j x = l

theorem mark_star [DecidableEq V] {L : List E} (all : ∀ e, e ∈ L)
    (sub : Cubic p L) (j : Point V E → Nat) (v : V) : Budget (incidentNames p j v) 4 := by
  let l := (allDarts L).filter (fun x => decide (site p x = v))
  refine ⟨j (.inl v) :: l.map (fun x => j (.inr x)),?_,?_⟩
  · rw [List.length_cons,List.length_map]
    exact Nat.succ_le_succ ((star_size p v L).symm ▸ sub v)
  · rintro z ⟨x|x,g,rfl⟩
    · rw [owner] at g; rw [g]; exact .head _
    · exact .tail _ (List.mem_map.mpr ⟨x,List.mem_filter.mpr
        ⟨(darts_in _ _).mpr (all _),decide_eq_true g⟩,rfl⟩)

theorem mark_size [DecidableEq V] {L : List E} (all : ∀ e, e ∈ L)
    (sub : Cubic p L) (j : Point V E → Nat) {m : Nat} (h : Budget D m) :
    Budget (marks p j D) (4*m) := by
  obtain ⟨l,z,t⟩ := h
  apply (Budget.many l (incidentNames p j) (fun v _ => mark_star all sub j v)).sub
    (by omega)
  rintro _ ⟨x,g,rfl⟩
  exact ⟨_,t _ g,_,rfl,rfl⟩

def parallel (p : Ends V E) (D : PredV V) (a : Signal V) :=
  ∀ e, ¬D (p e).1 → ¬D (p e).2 → a (p e).1 = a (p e).2

theorem share (h : parallel p D a) : parallel (ends p) (fun x => D (owner p x))
    (area p a) := by
  rintro (x|e)
  · exact fun _ _ => rfl
  · exact h e

def overlap (p : Ends V E) (j : Point V E → Nat) (scope : Signal Nat) (v : V) :=
  ∃ x, owner p x = v ∧ scope (j x) = true

def coincides (p : Ends V E) (q : Ends Y J) (r : Dart E → Dart E) (s : Dart J → Dart J)
    (M : Signal (Dart E)) (N : Signal (Dart J)) (j : Point V E → Nat) (k : Point Y J → Nat)
    (u : E → J) (D : PredV V) (a : Signal V) (scope : Signal Nat) :=
  ∀ v, ¬D v → overlap p j scope v → ∃ w, Aligned p q r s M N j k u v w (a v)

theorem local_change (i : Inject j) (t : Inject k)
    (old : ∀ l, area0 l = true → ∃ x, j x = l)
    (marked : ∀ l, marks p j D l → C l) (flat : parallel p D a)
    (ok : coincides p q r s M N j k u D a scope) :
    ∃ turn, LocalPatch (numberedEdges p j) (numberedEdges q k) (rot r) (rot s)
      (arrows p j M) (arrows q k N) (route u) (unavailable area0 scope C) turn := by
  obtain ⟨f,e,_⟩ := Patch.extend_bits i (area p a)
  have free (x) (l : ¬unavailable area0 scope C (j x)) : ¬D (owner p x) :=
    fun m => l (.inl (marked _ ⟨x,m,rfl⟩))
  refine ⟨f,?_,?_⟩
  · intro l m
    obtain ⟨x,rfl⟩ := old _ (Classical.byContradiction (fun g => m (.inr (.inl g))))
    obtain ⟨w,z⟩ := ok _ (free _ m)
      ⟨x,rfl,Classical.byContradiction (fun g => m (.inr (.inr g)))⟩
    rw [e]; exact z.star_change i t rfl
  · intro y l m
    change f (j (ends p y).1) = f (j (ends p y).2)
    rw [e,e]
    exact share flat _ (free _ l) (free _ m)

end Reach.Thirds
