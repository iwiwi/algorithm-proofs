module
public import Reach.SimplePorts

@[expose] public section

/-! Matching a dart by the names of its ordered endpoints. -/
namespace Reach.Naming
open Flux Tape Thirds
variable {V Y E J : Type} {p : Ends V E} {q : Ends Y J}
    {r : Dart E → Dart E} {s : Dart J → Dart J} {M : Signal (Dart E)} {N : Signal (Dart J)}
    {a : V → Nat} {b : Y → Nat} {x : Dart E} {y : Dart J}

def first (p : Ends V E) (a : V → Nat) (x : Dart E) := a (site p x)
def key (p : Ends V E) (a : V → Nat) (x : Dart E) := (first p a x,first p a (twin x))
def pair (p : Ends V E) (a : V → Nat) (e : E) := (a (p e).1,a (p e).2)
def sorted (p : Ends V E) (a : V → Nat) := ∀ e, a (p e).1 < a (p e).2
def orderBit (p : Ends V E) (a : V → Nat) (e : E) := decide (a (p e).2 < a (p e).1)

theorem normalize (i : Inject a) (ne : simpleEnds p) :
    sorted (rev p (orderBit p a)) a := by
  intro e
  unfold rev orderBit
  split
  · rename_i h; exact of_decide_eq_true h
  · rename_i h
    have d : a (p e).1 ≠ a (p e).2 := fun u => ne e (i u)
    simp at h
    exact Nat.lt_of_le_of_ne h d

theorem key_inj (i : Inject a) (g : Ports.Simple p) : Inject (key p a) := by
  intro x y h
  exact g.distinct x y (i (Prod.mk.inj h).1) (i (Prod.mk.inj h).2)

theorem pair_inj (i : Inject a) (g : Ports.Simple p) : Inject (pair p a) := by
  intro x y h
  have e : (x,false) = (y,false) := key_inj i g (x := (x,false)) (y := (y,false)) h
  exact (Prod.mk.inj e).1

theorem reverse_key (p : Ends V E) (a : V → Nat) (x : Dart E) :
    key p a (twin x) = (key p a x).swap := by simp [key,twin_twin]

theorem renumber (p : Ends V E) (a : V → Nat) (h : Signal E) (x : Dart E) :
    key (rev p h) a (remap h x) = key p a x := by
  rw [key,key,first,first,first,first,← flip,retag,retag]

theorem direction (h : sorted p a) (x : Dart E) :
    x.2 = true ↔ (key p a x).2 < (key p a x).1 := by
  rcases x with ⟨e,z⟩
  cases z
  · exact ⟨fun l => (nomatch l),fun t => (Nat.lt_asymm (h e) t).elim⟩
  exact ⟨fun _ => h e,fun _ => rfl⟩

theorem same_bit (h : sorted p a) (g : sorted q b)
    (m : key p a x = key q b y) : x.2 = y.2 := by
  rw [Bool.eq_iff_iff,direction h,direction g,m]

theorem same_pair (h : sorted p a) (g : sorted q b)
    (m : key p a x = key q b y) : pair p a x.1 = pair q b y.1 := by
  have t := same_bit h g m
  rcases x with ⟨e,z⟩
  rcases y with ⟨f,w⟩
  change z = w at t
  subst w
  cases z
  · exact m
  exact congrArg Prod.swap m

theorem all_keys {e : E} {f : J} (m : pair p a e = pair q b f) (z : Bool) :
    key p a (e,z) = key q b (f,z) := by
  cases z
  · exact m
  exact congrArg Prod.swap m

def Renames (p : Ends V E) (q : Ends Y J) (a : V → Nat) (b : Y → Nat) (u : E → J) :=
  ∀ e f, pair p a e = pair q b f → u e = f

theorem exists_rename (i : Inject b) (g : Ports.Simple q) (j : Nonempty J)
    (p : Ends V E) (a : V → Nat) : ∃ u : E → J, Renames p q a b u := by
  classical
  refine ⟨fun e => if h : ∃ f, pair p a e = pair q b f then Classical.choose h
    else Classical.choice j,?_⟩
  intro e f eq
  have z : ∃ f, pair p a e = pair q b f := ⟨f,eq⟩
  dsimp only
  rw [dite_eq_left z]
  exact pair_inj i g ((Classical.choose_spec z).symm.trans eq)

theorem Renames.lift {u : E → J} (e : Renames p q a b u)
    (h : sorted p a) (g : sorted q b) (m : key p a x = key q b y) :
    carry u x = y := Prod.ext (e _ _ (same_pair h g m)) (same_bit (x := x) h g m)

end Reach.Naming
