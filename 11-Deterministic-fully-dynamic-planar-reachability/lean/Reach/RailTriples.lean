module
public import Reach.RailZone

@[expose] public section

/-! Three rows per departure. The middle dart crosses to the opposite end precisely for retained edges. -/
namespace Reach.Rails
open Alg Flux Tape Thirds Bracket
variable {V E F X : Type} {p : Ends V E} {d : Ends F E} {r : Dart E → Dart E}
  {u : E → Nat} {v : V → Nat} {j : Dart E → Nat} {L H : List E} {U : List V} {W : List F}
  {N M : Tree Nat} {S : Foil.Sheet} {T : Foil.Tags} {a : Signal V} {x y z : V}
  {e : E} {w : Dart E} {i k n b : Nat}

def fromId (N : Tree Nat) (t : Foil.Row) := atId N (Foil.out t).1
def toId (N : Tree Nat) (t : Foil.Row) := atId N (Foil.out t).2.1
def leave (t : Foil.Row) : Bay.Row :=
  (pair 0 t.1,pair 1 t.1,pair 2 t.1,center (Foil.out t).1,tip t.1,pair 0 t.1,true)
def returnTo (t : Foil.Row) : Bay.Row :=
  (pair 1 t.1,pair 0 t.1,pair 0 (Foil.rotation t),tip t.1,center (Foil.out t).1,pair 0 t.1,true)
def cross (t : Foil.Row) (b : Bool) : Bay.Row :=
  (pair 2 t.1,pair 2 (Foil.mate t),pair 1 (if b then Foil.mate t else t.1),
    tip t.1,tip (Foil.mate t),pair 1 (Foil.out t).2.2,b)
def matchAt (N : Tree Nat) (t : Foil.Row) := decide (fromId N t = toId N t)
def triple (N : Tree Nat) (t : Foil.Row) := [leave t,returnTo t,cross t (matchAt N t)]
def block (v : V → Nat) (N : Tree Nat) (i : Nat) : Signal V :=
  fun x => decide (partId v N x = i)

theorem forms (h : Inject v) (q : Inject j) (r : Dart E → Dart E) (u : E → Nat)
    (l : partId v N (site p w) = i) :
    let R := row p r u v j (block v N i)
    let t := Foil.form p r u v j w
    leave t = R (outer w) ∧ returnTo t = R (back w) ∧
    cross t (matchAt N t) = R (Thirds.inner w) := by
  have m : block v N i (site p w) = true := decide_eq_true l
  have a : matchAt N (Foil.form p r u v j w) = block v N i (site p (twin w)) := by
    change decide (partId v N (site p w) = partId v N (site p (twin w))) = _
    simp [l,block,eq_comm]
  dsimp only [row,Bay.form,spin,move]
  have e : keep p v j (block v N i) (.inl w) = true := (kept_spoke h q _).trans m
  have g : keep p v j (block v N i) (.inr w.1) = block v N i (site p (twin w)) := by
    rw [kept_link h q w,m,Bool.true_and]
  simp only [a,show (outer w).1 = Sum.inl w from rfl,show (back w).1 = Sum.inl w from rfl,
    show (Thirds.inner w).1 = Sum.inr w.1 from rfl,e,g,ite_true]
  refine ⟨rfl,rfl,?_⟩
  have twin_eq : twin (Thirds.inner w) = Thirds.inner (twin w) := rfl
  rw [graph,twin_eq,relabeled,relabeled,site_inner,site_inner]
  cases block v N i (site p (twin w)) <;> rfl

end Reach.Rails
