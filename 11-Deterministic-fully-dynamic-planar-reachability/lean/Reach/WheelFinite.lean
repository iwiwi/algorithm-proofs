module
public import Reach.WheelRun

@[expose] public section

/-! Relabel the DFS drawing by bounded vertices so that its darts can be transported through the finite sphere construction. -/
namespace Reach.Wheel
open Flux Tape Alg Ports
variable {V E F : Type} {f : Frame V F E}
  {L : List E} {U : List V} {W : List F} {x y : Dart E} {i k n R : Nat}
open Wagner Model
variable {G : Rel Nat} {A : Wave.Arcs} {T : Tree DF.Call}


def inside (G : Rel Nat) (n : Nat) := ∀ i k, G i k → i < n ∧ k < n
def restricted (G : Rel Nat) (n : Nat) : Graph n := fun i k => G i.val k.val
def toKey (a : Fin n × Fin n) : DF.Call := (a.1.val,a.2.val)

def describes {H : Graph n} (T : Tree DF.Call) (d : Drawing H) :=
  ∀ i : d.X, T.get (DF.addr (toKey (Rotation.ray d i))) =
    some (toKey (Rotation.ray d (d.s.r i)))

theorem restrict (d : Drawing G) (b : inside G n) (g : DF.presentDrawing T d) :
    ∃ h : Drawing (restricted G n), describes T h := by
  let v (x : d.X) : Fin n := ⟨d.p x,(b _ _ (d.edge x)).1⟩
  have q (x y) : v x = v y ↔ d.p x = d.p y := ⟨fun h => congrArg Fin.val h,fun h => Fin.ext h⟩
  have e (a b : Fin n) : restricted G n a b ↔ ink d.s v a b := by
    rw [restricted,d.joins]
    exact ⟨fun ⟨x,h,p,t⟩ => ⟨x,h,Fin.ext p,Fin.ext t⟩,
      fun ⟨x,h,p,t⟩ => ⟨x,h,congrArg Fin.val p,congrArg Fin.val t⟩⟩
  exact ⟨⟨d.X,d.dart,d.s,v,fun x y => (d.spot x y).trans (q x y).symm,e,
    fun x h => d.different x ((q _ _).mp h),
    fun x y a b => d.simple x y ((q _ _).mp a) ((q _ _).mp b),d.connected,d.flat⟩,g⟩

theorem key_inj : Inject (toKey (n:=n)) :=
  fun {_ _} e => Prod.ext (Fin.ext (congrArg Prod.fst e)) (Fin.ext (congrArg Prod.snd e))

theorem addr_inj : Inject DF.addr :=
  fun {_ _} e => Prod.ext (pair_inj e).1 (pair_inj e).2

def readNext (T : Tree DF.Call) (a : DF.Call) :=
  (T.get (DF.addr a)).getD (0,0)

def writes (T : Tree DF.Call) (a : DF.Call) : Needle :=
  (DF.addr a, DF.addr a.swap, DF.addr (readNext T a))

def needles (T : Tree DF.Call) (A : Wave.Arcs) := A.map (writes T)

def code (v : V → Nat) (f : Frame V F E) (x : Dart E) : DF.Call :=
  (v (site f.p x),v (site f.p (twin x)))

theorem swap (v : V → Nat) (f : Frame V F E) (x : Dart E) :
    code v f (twin x) = (code v f x).swap := by simp [code,twin_twin]

end Reach.Wheel
