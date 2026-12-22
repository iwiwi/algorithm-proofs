module
public import Reach.WeldRun
public import Reach.Subleaf

@[expose] public section

/-! Global even vertex names for the twice subdivided wheel graph. Direction names distinguish all three darts per departure. -/
namespace Reach.Rails
open Alg Flux Tape Thirds Bracket
variable {V E F X : Type} {p : Ends V E} {d : Ends F E} {r : Dart E → Dart E}
  {u : E → Nat} {v : V → Nat} {j : Dart E → Nat} {L H : List E} {U : List V} {W : List F}
  {N M : Tree Nat} {S : Foil.Sheet} {T : Foil.Tags} {a : Signal V} {x y z : V}
  {e : E} {w : Dart E} {i k n b : Nat}

def center (n : Nat) := 2*pair 0 n
def tip (n : Nat) := 2*pair 1 n
def name (v : V → Nat) (j : Dart E → Nat) : Point V E → Nat
  | .inl x => center (v x)
  | .inr x => tip (j x)
def edge (u : E → Nat) (j : Dart E → Nat) : Rail E → Nat
  | .inl x => pair 0 (j x)
  | .inr x => pair 1 (u x)
def dart (j : Dart E → Nat) : Dart (Rail E) → Nat
  | (.inl x,false) => pair 0 (j x)
  | (.inl x,true) => pair 1 (j x)
  | (.inr e,b) => pair 2 (j (e,b))
def graph (p : Ends V E) (v : V → Nat) (j : Dart E → Nat) :=
  relabel (Thirds.ends p) (name v j)

theorem double_eq : 2*i = 2*k ↔ i=k := by omega

theorem center_eq : center i = center k ↔ i = k := by simp [center,double_eq,pair_iff]
theorem tip_eq : tip i = tip k ↔ i = k := by simp [tip,double_eq,pair_iff]
theorem clash (i k) : center i ≠ tip k := by simp [center,tip,double_eq,pair_iff]

theorem names (b : Inject v) (t : Inject j) : Inject (name v j) := by
  intro x y
  rcases x with x|x <;> rcases y with y|y <;>
    simp only [name,center_eq,tip_eq]
  · exact fun h => congrArg Sum.inl (b h)
  · exact fun h => False.elim (clash _ _ h)
  · exact fun h => False.elim (clash _ _ h.symm)
  exact fun h => congrArg Sum.inr (t h)

theorem edges (b : Inject u) (t : Inject j) : Inject (edge u j) := by
  intro x y
  rcases x with x|x <;> rcases y with y|y <;> simp [edge,pair_iff]
  · exact fun h => t h
  exact fun h => b h

theorem darts (t : Inject j) : Inject (dart j) := by
  intro x y
  obtain ⟨a,h⟩ := slots x
  obtain ⟨b,g⟩ := slots y
  rcases h with rfl|rfl|rfl <;> rcases g with rfl|rfl|rfl <;>
    simp [outer,back,Thirds.inner,dart,pair_iff]
  · exact fun h => t h
  · exact fun h => t h
  exact fun h => Prod.mk.inj (t h)

theorem even_name (v : V → Nat) (j : Dart E → Nat) (x) : Sockets.real (name v j x) := by
  cases x <;> simp [Sockets.real,name,tip,center]

end Reach.Rails
