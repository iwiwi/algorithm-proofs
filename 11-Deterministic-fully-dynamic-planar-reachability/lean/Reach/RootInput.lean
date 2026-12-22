module
public import Reach.SupportMinor
public import Reach.DriverCheck

@[expose] public section

/-! The promised directed graph, without any rotations, induces exactly the symmetric support given to the embedding algorithm. -/
namespace Reach.DF
open Wagner Flux Tape Alg
variable {A : State} {E L : Wave.Arcs} {r s x y z u v w n : Nat}
  {X V : Type} {a b c : Branch A E} {e f : Back A E}

open Process

def sym (E : Wave.Arcs) := E ++ E.map Prod.swap

theorem sym_iff : Wave.arc (sym E) x y ↔ Wave.arc E x y ∨ Wave.arc E y x := by
  simp [sym,Wave.arc]; grind

theorem sym_length (E : Wave.Arcs) : (sym E).length = 2 * E.length := by
  simp [sym,Nat.two_mul]

theorem raw_range {f : Source} (a : Wave.arc f.raw x y) : x < f.n ∧ y < f.n := by
  obtain ⟨⟨u,v⟩,_,m⟩ := List.mem_map.mp a
  change (u.val,v.val)=(x,y) at m
  cases m; exact ⟨u.isLt,v.isLt⟩

theorem raw_edges (f : Source) (i j : Fin f.n) :
    Wave.arc f.raw i.val j.val ↔ Model.inputGraph f.list i j := by
  constructor
  · intro a
    obtain ⟨⟨u,v⟩,m,e⟩ := List.mem_map.mp a
    change (u.val,v.val)=(i.val,j.val) at e
    rw [Fin.ext (congrArg Prod.fst e),Fin.ext (congrArg Prod.snd e)] at m
    exact m
  exact fun m => List.mem_map.mpr ⟨(i,j),m,rfl⟩

theorem sym_range {f : Source} (a : Wave.arc (sym f.raw) x y) : x < f.n ∧ y < f.n :=
  (sym_iff.mp a).elim raw_range fun p => (raw_range p).symm

theorem promises (f : Source) : Input (sym f.raw) (List.range f.n) :=
  fun _ _ a => ⟨List.mem_range.mpr (sym_range a).1,sym_iff.mpr (sym_iff.mp a).symm⟩

theorem minor_promise (f : Source) : allowed (plain (sym f.raw)) := by
  apply allowed_image (P:=fun x => x < f.n) (ground_allowed f.legal)
    (fun _ _ e => sym_range e.1) (fun x => ⟨x.val,x.property⟩)
    (fun {_ _} e => Subtype.ext (congrArg Fin.val e))
  intro x y e
  let a : Fin f.n := ⟨x.val,x.property⟩
  let b : Fin f.n := ⟨y.val,y.property⟩
  exact ⟨fun p => e.2 (congrArg Fin.val p),
    (sym_iff.mp e.1).imp (raw_edges f a b).mp (raw_edges f b a).mp⟩

def memory (f : Source) := atlas (sym f.raw) (List.range f.n)

theorem embedding (f : Source) : Correct (sym f.raw) (List.range f.n) (memory f) :=
  (promises f).correct (minor_promise f)

end Reach.DF
