module
public import Reach.BayEqCost

@[expose] public section

/-! Compute both assignments, then validate the unsigned one. The signed one is used only if erasing signs would be incorrect. -/
namespace Reach.Bay
open Flux Tape Alg
variable {E F : Type} {p : Ends Nat E} {d : Ends F E} {r : Dart E → Dart E}
  {a : Signal Nat} {k : Signal E} {u : E → Nat} {j : Dart E → Nat}
  {L : List E} {W : List F} {i : F → F} {x y z : Dart E} {w : List (Dart E)}
  {t : F} {b : Bool} {n m g : Nat}
variable {S : Sheet} [DecidableEq E] [DecidableEq F]
variable {A : Signal Nat} {K : Signal E} {I : F → F} {P : Sheet}
  {z : Signal E}

open Contours
def sample (S : Sheet) (t : Row) := measure S (edge t) (src t) (dst t)
def constraint (P S : Sheet) (b : Bool) (t : Row) : Arc :=
  (src t,dst t,sample P t ^^ (if b then sample S t else false))
def equations (P S : Sheet) (b : Bool) :=
  (S.filter keep).map (constraint P S b)
abbrev Clamp := Bool × Bits
def select (l r : List Arc) : Clamp :=
  let z := eqns l
  if passes l z then (false,z) else (true,eqns r)
def clamp (P S : Sheet) := select (equations P S false) (equations P S true)
def color (P S : Sheet) := Hub.sign (clamp P S).2
def mode (P S : Sheet) := (clamp P S).1

omit [DecidableEq E] [DecidableEq F] in
theorem form_sample (P : Sheet) (x : Dart E) :
    sample P (form p r k u j x) = volt p u P x.1 := measured u P x

omit [DecidableEq E] in
theorem Atlas.constraints (h : Atlas p d r a k L i u j S) (P) (b) (c) :
    Solves (equations P S b) c ↔ Fits p k (volt p u P) (volt p u S) b c := by
  have rule (x : Dart E) :
      let z := constraint P S b (form p r k u j x)
      z.2.2 = (c z.1 ^^ c z.2.1) ↔
        (volt p u P x.1 ^^ (if b then volt p u S x.1 else false)) = delta p c x.1 := by
    simp only [constraint,form_sample,src,dst]
    rw [delta_pair (ends p x)]
    rfl
  constructor
  · intro v e t
    let x := (e,false)
    exact (rule x).mp (v _ (List.mem_map_of_mem
      (List.mem_filter.mpr ⟨h.row (x:=x) (h.land.kept x t),t⟩)))
  intro v z t
  obtain ⟨w,e,rfl⟩ := List.mem_map.mp t
  obtain ⟨m,n⟩ := List.mem_filter.mp e
  obtain ⟨x,_,rfl⟩ := (h.rows _).mp m
  exact (rule x).mpr (v _ n)

theorem selected (v : Bool → List Arc) (h : ∃ b c, Solves (v b) c) :
    Solves (v (select (v false) (v true)).1) (Hub.sign (select (v false) (v true)).2) := by
  simp only [select]
  split
  · rename_i e; exact (passes_iff _).mp e
  rename_i n
  obtain ⟨b,c,t⟩ := h
  cases b
  · exact False.elim (n ((passes_iff _).mpr (found t)))
  exact found t

theorem Atlas.clamped (h : Atlas p d r a k L i u j S) (w : Atlas p d r A K L I u j P)
    (e : ∀ x, a x = true → A x = true) (f : ∀ x, k x = true → K x = true) :
    Fits p k (volt p u P) (volt p u S) (mode P S) (color P S) := by
  obtain ⟨b,c,t⟩ := h.relative w e f
  exact (h.constraints ..).mp (selected (equations P S) ⟨b,c,(h.constraints ..).mpr t⟩)

end Reach.Bay
