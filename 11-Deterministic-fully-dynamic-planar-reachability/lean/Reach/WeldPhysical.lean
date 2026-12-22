module
public import Reach.SocketShiftCost

@[expose] public section

/-! The signed physical network. Direction deletions select darts and leave all geometric data fixed. -/
namespace Reach.Weld
open Alg Signs Sweeps Contours Flux Tape
variable {E F X : Type} {p : Ends Nat E} {d : Ends F E} {r : Dart E → Dart E}
  {u : E → Nat} {j : Dart E → Nat} {L : List E} {i : F → F}
  {a b : Signal Nat} {k K z y : Signal E} {D : PredV (Dart E)}
  {f : Nat → Bool} {v : Bool} {S P : Bay.Sheet} {W M : Mesh} {l : List Arc}
  {H G : Net Nat} {x w : Sheet Nat} {T U : PredV Nat} {A : X → Signal Nat}

def direct (p : Ends Nat E) (k : Signal E) (D : PredV (Dart E)) (z : Signal E) : Net Nat :=
  fun x y => ∃ h, k h.1 = true ∧ D h ∧ site p h = x.1 ∧ site p (twin h) = y.1 ∧
    (x.2 ^^ y.2) = z h.1
def main (p : Ends Nat E) (a : Signal Nat) (D : PredV (Dart E)) (z : Signal E) :=
  direct p (internal p a) D z
def front (p : Ends Nat E) (a : Signal Nat) := Bay.terminals p a (internal p a)
def arcs (p : Ends Nat E) (k : Signal E) (D : PredV (Dart E)) : Rel Nat :=
  fun x y => ∃ h, k h.1 = true ∧ D h ∧ site p h = x ∧ site p (twin h) = y

theorem symmetric (p : Ends Nat E) (k D z) : Sym (direct p k D z) := by
  rintro x y ⟨h,t,q,r,s,m⟩
  refine ⟨h,t,q,r,s,?_⟩
  rw [←m]; simp [Signs.flip]

theorem plain_direct (p : Ends Nat E) (k D z) :
    plain (direct p k D z) = arcs p k D := by
  funext x y; apply propext
  constructor
  · rintro ⟨a,b,h,t,q,r,s,_⟩; exact ⟨h,t,q,r,s⟩
  rintro ⟨h,t,q,r,s⟩
  exact ⟨false,z h.1,h,t,q,r,s,Bool.false_xor _⟩

theorem respects (all : ∀ e, e ∈ L) : Respects (direct p k D z) (L.filter k) p z := by
  rintro x y ⟨h,t,_,r,s,m⟩
  exact ⟨h.1,List.mem_filter.mpr ⟨all _,t⟩,by rw [←r,←s]; exact ends p h,m⟩

theorem drawing [DecidableEq E] [DecidableEq F]
    (h : Bay.Atlas p d r a (internal p a) L i u j S) (D) :
    Drawn (Bay.view S) (front p a) (main p a D (Bay.volt p u S)) :=
  h.drawn (symmetric _ _ _ _) (respects h.land.labels)

theorem erased (p : Ends Nat E) (k D z) (b : Bool) :
    Sockets.eraseIf b (direct p k D z) = direct p k D (fun e => if b then z e else false) := by
  cases b
  · rw [Sockets.eraseIf,ite_eq_right (by decide),plain_direct]
    funext x y; apply propext
    simp only [Words.separate,arcs,direct,ite_false,reduceCtorEq]
    grind
  rfl

theorem xor_rule (z y a b f g : Bool) (h : (z ^^ y) = (f ^^ g)) :
    ((a ^^ f) ^^ (b ^^ g)) = y ↔ (a ^^ b) = z := by
  revert h; cases a <;> cases b <;> cases f <;> cases g <;> cases y <;> cases z <;> decide

theorem rebase (h : Bay.Fits p k z y v f) :
    gauge f (Sockets.eraseIf v (direct p k D y)) = direct p k D z := by
  rw [erased]
  funext x w
  apply propext
  simp only [gauge,direct,swapAt]
  refine exists_congr fun e => and_congr_right fun t => and_congr_right fun _ =>
    and_congr_right fun a => and_congr_right fun b => ?_
  have d := h e.1 t
  rw [delta_pair (ends p e)] at d
  change _ = (f (site p e) ^^ f (site p (twin e))) at d
  rw [a,b] at d
  exact xor_rule _ _ _ _ _ _ d

end Reach.Weld
