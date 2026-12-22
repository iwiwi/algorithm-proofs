module
public import Reach.Subspin

@[expose] public section

/-! Vertex stars after subdivision. Dual walks around old vertices
replace each entry by the corresponding incident end. -/
namespace Reach.Thirds
open Flux Tape
variable {V F E : Type} [DecidableEq V] [DecidableEq E]
    {p : Ends V E} {d : Ends F E} {L : List E}

def simpleEnds (p : Ends V E) := ∀ e, (p e).1 ≠ (p e).2
def pin (p : Ends V E) (v : V) (e : E) : Rail E :=
  .inl (e,decide ((p e).2 = v))

omit [DecidableEq E] in
theorem follow_pin {x y : F} {e : E} (a : joins d e x y) (v : V) :
    joins (side d) (pin p v e) x y := by
  by_cases h : (p e).2 = v
  · simp [joins,side,pin,site,twin,h]
    rcases a with w|w <;> simp [w]
  · simp [joins,side,pin,site,twin,h]
    rcases a with w|w <;> simp [w]

omit [DecidableEq E] in
theorem turn {a b : F} (w : Walk d a b L) (v : V) :
    Walk (side d) a b (L.map (pin p v)) := by
  induction w with
  | nil => exact .nil _
  | step j _ ih => exact .step (follow_pin j v) ih

theorem old_star (ne : simpleEnds p) (v : V) :
    star (ends p) (.inl v) (rails L) = (star p v L).map (pin p v) := by
  induction L with
  | nil => rfl
  | cons e l ih =>
    change star (ends p) (.inl v)
      (.inl (e,false):: .inr e :: .inl (e,true) :: rails l) = _
    by_cases m : (p e).1 = v
    · have t : (p e).2 ≠ v := fun h => ne e (m.trans h.symm)
      simp [star,ends,site,m,t,pin,ih]
    · by_cases t : (p e).2 = v <;> simp [star,ends,site,m,t,pin,ih]

def atPin (x : Dart E) : List (Rail E) :=
  if x.2 then [.inr x.1,.inl x] else [.inl x,.inr x.1]

theorem new_star (p : Ends V E) (nd : L.Nodup) (x : Dart E) :
    star (ends p) (.inr x) (rails L) = if x.1 ∈ L then atPin x else [] := by
  induction L with
  | nil => simp [rails,star]
  | cons e l ih =>
    obtain ⟨miss,h⟩ := List.nodup_cons.mp nd
    change star (ends p) (.inr x)
      (.inl (e,false):: .inr e :: .inl (e,true) :: rails l) = _
    rcases x with ⟨f,b⟩
    by_cases eq : e = f
    · subst f; cases b <;> simp [star,ends,ih h,miss,atPin]
    · cases b <;> simp [star,ends,ih h,eq,Ne.symm eq]

omit [DecidableEq V] [DecidableEq E] in
theorem reverse_turn (d : Ends F E) (x : Dart E) :
    ∃ a, Walk (side d) a a (atPin x) := by
  rcases x with ⟨e,b⟩
  refine ⟨(d e).1,?_⟩
  cases b
  · exact .step (b := (d e).2) (.inl rfl) (.step (.inr rfl) (.nil _))
  · exact .step (b := (d e).2) (.inl rfl) (.step (.inl rfl) (.nil _))

theorem around (s : Rotation p d L) (ne : simpleEnds p) (nd : L.Nodup)
    (all : ∀ e, e ∈ L) : Rotation (ends p) (side d) (rails L) := by
  rintro (v|x)
  · obtain ⟨a,l,w,q⟩ := s v
    rw [old_star ne]
    exact ⟨a,_,turn w v,q.map _⟩
  · obtain ⟨a,w⟩ := reverse_turn d x
    rw [new_star p nd,ite_eq_left (all _)]
    exact ⟨a,_,w,List.Perm.refl _⟩

end Reach.Thirds
