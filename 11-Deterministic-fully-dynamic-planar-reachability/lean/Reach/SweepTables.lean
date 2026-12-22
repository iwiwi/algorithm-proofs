module
public import Reach.OrderedWave

@[expose] public section

/-! Forward and reverse wave tables are an implementation of the priority sweeps used in the signed certificate proofs. -/
namespace Reach.Sweeps
open Alg Contours Signs Gap Same Prune Publish Brush
variable {n i j k p x y z a b d : Nat} {A B : Wave.Arcs} {H : Rel Nat}
  {pos : Nat → Nat} {l : List Arc} {v w : List Nat} {c : Frame Nat} {T : PredV Nat}
  {E : Net Nat} {s t : Sheet Nat} {u : Bool}

def forget (l : List Arc) : Wave.Arcs := l.map fun a => (a.1,a.2.1)
def ahead (l : List Arc) (A : Wave.Arcs) := paint (forget l) A
def behind (l : List Arc) (A : Wave.Arcs) := paint (invert (forget l)) A

theorem forget_eq (l : List Arc) : Wave.arc (forget l) = present l := by
  funext x y
  apply propext
  rw [present,Sparse.proj,Wave.arc,forget,List.mem_map]
  exact ⟨fun ⟨⟨a,b,d⟩,m,k⟩ => by cases k; exact ⟨d,m⟩,
    fun ⟨b,m⟩ => ⟨_,m,rfl⟩⟩

theorem invert_eq (A : Wave.Arcs) : Wave.arc (invert A) = rev (Wave.arc A) := by
  funext x y
  apply propext
  simp [Wave.arc,invert,rev]; grind

theorem ahead_eq (l : List Arc) (g : ordered A) :
    (ahead l A).get = (forward l A).owner := by
  have a := paint_first (forget l) g
  rw [forget_eq] at a
  exact same_first a (propagate l g).2

theorem behind_eq (l : List Arc) (g : ordered A) :
    (behind l A).get = (backward l A).owner := by
  have a := paint_first (invert (forget l)) g
  rw [invert_eq,forget_eq] at a
  exact same_first a (retrieve l g).2

abbrev PairTable := Tree Nat × Tree Nat
def both (l : List Arc) (A : Wave.Arcs) (n : Nat) : PairTable :=
  (behind l A,behind l (down n A))
def value (d : PairTable) (n x : Nat) := combine n (d.1.get x) (d.2.get x)
def reached (l : List Arc) (x : Nat) := Wave.search (forget l) [(x,true)]

theorem value_eq (l : List Arc) (g : ordered A) (n : Nat) :
    value (both l A n) n = rangeRows l A n := by
  funext x
  simp only [both,value,rangeRows,behind_eq l g,behind_eq l (down_order g n)]

theorem reached_eq (l : List Arc) (x y : Nat) :
    ((reached l x).get y).isSome = (Sparse.run l x).seen y := by
  apply Bool.eq_iff_iff.mpr
  change Wave.reach (forget l) x y = true ↔ _
  rw [Wave.reach_spec,forget_eq,(Sparse.checked l x).2]

end Reach.Sweeps
