module
public import Reach.BayRelative

@[expose] public section

/-! Solving and checking a list of equality and inequality constraints on vertex signs. -/
namespace Reach.Bay
open Flux Tape Alg
variable {E F : Type} {p : Ends Nat E} {d : Ends F E} {r : Dart E → Dart E}
  {a : Signal Nat} {k : Signal E} {u : E → Nat} {j : Dart E → Nat}
  {L : List E} {W : List F} {i : F → F} {x y z : Dart E} {w : List (Dart E)}
  {t : F} {b : Bool} {n m g : Nat}

open Contours
def wire (v : List Arc) (b : Bool) : Hub.Wiring :=
  let rows := v.filter (fun x => x.2.2 == b)
  (rows.map (fun x => (x.1,x.2.1)),rows.map (fun x => (x.2.1,x.2.1)))
def eqns (v : List Arc) := Hub.run (wire v false) (wire v true) (v.map Prod.fst)
def Solves (v : List Arc) (c : Signal Nat) :=
  ∀ x ∈ v, x.2.2 = (c x.1 ^^ c x.2.1)
def fails (c : Signal Nat) (x : Arc) := x.2.2 ^^ (c x.1 ^^ c x.2.1)
def passes (v : List Arc) (T : Bits) := (v.filter (fails (Hub.sign T))).isEmpty

variable {v : List Arc} {c : Signal Nat}

theorem wire_link : Hub.link (wire v b) n m ↔ (n,m,b) ∈ v := by
  constructor
  · rintro ⟨i,p,q⟩
    obtain ⟨⟨u,z,y⟩,t,l⟩ := List.mem_map.mp p
    obtain ⟨⟨_,a,_⟩,_,r⟩ := List.mem_map.mp q
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj r
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj l
    obtain ⟨r,e⟩ := List.mem_filter.mp t
    exact (show y = b from beq_iff_eq.mp e) ▸ r
  intro p
  have d : (n,m,b) ∈ v.filter (fun x => x.2.2 == b) := List.mem_filter.mpr ⟨p,by simp⟩
  exact ⟨m,List.mem_map_of_mem d,List.mem_map_of_mem d⟩

theorem solves_iff : Solves v c ↔ Hub.Sat (wire v false) (wire v true) c := by
  constructor
  · intro h
    constructor
    · intro x y p; simpa using (h _ (wire_link.mp p)).symm
    intro x y p; simpa using (h _ (wire_link.mp p)).symm
  rintro ⟨q,r⟩ ⟨x,y,b⟩ t
  cases b
  · simp [q x y (wire_link.mpr t)]
  simp [r x y (wire_link.mpr t)]

theorem covered (v : List Arc) (b : Bool) : Hub.covered (wire v b) (v.map Prod.fst) :=
  fun _ _ p => List.mem_map_of_mem (wire_link.mp p)

theorem found (h : Solves v c) : Solves v (Hub.sign (eqns v)) :=
  solves_iff.mpr (Hub.correct ⟨_,solves_iff.mp h⟩ (covered v false) (covered v true))

theorem passes_iff (T : Bits) : passes v T = true ↔ Solves v (Hub.sign T) := by
  rw [passes,List.isEmpty_iff,List.eq_nil_iff_forall_not_mem]
  simp [Solves,fails]

end Reach.Bay
