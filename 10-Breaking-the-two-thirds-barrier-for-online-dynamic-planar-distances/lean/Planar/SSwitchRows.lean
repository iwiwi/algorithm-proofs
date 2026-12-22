module
public import Planar.SGarden

@[expose] public section

noncomputable section
namespace Planar.SCPU
open Cell QFast QMinimum
open scoped Classical

def setKeys (q : Key → Bool) (z : Bool) (L : List Key) (k : Key) :=
  if k ∈ L then z else q k
def setSites {V : Type} (p : V → Prop) (z : Bool) (L : List V) (x : V) :=
  if x ∈ L then z = true else p x

namespace Pane
variable (b : Pane) (w : b.V → Nat) {p : b.V → Prop} {q r : Key → Bool}
    {i : Nat}

theorem keep (a : ∀ j, j < b.nr i → q (i,j) = r (i,j)) :
    b.rowTree w q i = b.rowTree w r i := by
  unfold rowTree Sheet.plant;exact Replant.same_flags _ _ _ fun j _ => a j

theorem agree (a : ∀ k, b.book.has k → q k = r k) :
    b.trees w q = b.trees w r := by
  apply Trie.same
  intro i m
  refine congrArg Tree.store (b.keep _ (fun j h => a _ ⟨?_,?_⟩))
  · exact List.mem_range.mp (List.mem_reverse.mp m)
  · exact Nat.lt_of_lt_of_le h (Sheet.rows _)

theorem set_one (p : b.V → Prop) (z : Bool) (L : List b.V) (v : b.V) :
    b.trees w (setKeys (b.paint (setSites p z L)) z (b.book.index v)) =
      b.grove w (setSites p z (v::L)) := by
  apply b.agree
  intro k h
  simp only [setKeys,Book.mem_index,h,true_and,paint,setSites,List.mem_cons]
  by_cases e : b.book.atKey k = v
  · simp [e]
  by_cases sub : b.book.atKey k ∈ L <;> cases z <;> simp [e,sub]

end Pane

namespace Ctx
variable {I : Type} {G : Ctx I} {b : I → Pane} {w : ∀ i, (b i).V → Nat}
    {p : ∀ i, (b i).V → Prop} {q r : I → Key → Bool} {z : I → Bool}
    {j k : I → Nat} {v : ∀ i, (b i).V} {L : ∀ i, List (b i).V}

theorem Garden.edit (a : G.Garden b w) (u : G.Idx j) (l : G.Idx k)
    (m : ∀ i, j i < (b i).book.count) (t : G.Test (fun i => r i (j i,k i)))
    (e : ∀ i y, y ≠ (j i,k i) → q i y = r i y)
    (d : G.Fast (fun i => (b i).trees (w i) (q i))) :
    G.Fast (fun i => (b i).trees (w i) (r i)) := by
  have h := a.base.page u m
  have f := a.base.tree (w:=w) (q:=q) u m d
  have g := Tr.change (a.fee u m) h.cols l t f h.rows.log2.increment
    (h.rows.2.log.add (Small.const G 1)) h.rows
  apply Fast.write (f:=fun i n => Tree.store ((b i).rowTree (w i) (q i) n))
    (g:=fun i n => Tree.store ((b i).rowTree (w i) (r i) n))
    (n:=fun i => (b i).book.count) d u m
  · refine (cond (l.lt h.rows) g.rep f.rep).same ?_
    intro i
    simp only [decide_eq_true_eq]
    split
    · rename_i s
      exact congrArg Tree.store (SCPU.Sheet.reset _ _ (p:=fun x => q i (j i,x))
        (q:=fun x => r i (j i,x)) s (fun x _ n => e _ _ fun a => n (congrArg Prod.snd a)))
    · rename_i s
      exact congrArg Tree.store ((b i).keep _ fun x v => e _ _ fun h =>
        s (Nat.lt_of_le_of_lt (Nat.le_of_eq (congrArg Prod.snd h).symm) v))
  · intro i n _ y
    exact congrArg Tree.store ((b i).keep _ (fun _ _ => e _ _ fun h => y (congrArg Prod.fst h)))

theorem Garden.toggle (a : G.Garden b w) (u : G.InPane b v) (t : G.Test z)
    (d : G.Fast (fun i => (b i).trees (w i) (q i))) :
    G.Fast (fun i => (b i).trees (w i) (setKeys (q i) (z i) ((b i).book.index (v i)))) := by
  let f i l := (b i).trees (w i) (setKeys (q i) (z i) l)
  have e : G.Fast (fun i => f i []) := d.same (by intro i;apply Pane.agree;intro k _;simp [setKeys])
  refine Paid.quick (foldLinear (A:=fun _ => Key) (L:=Places b v)
    (code:=fun _ => key) (a.base.list u) f e ?_) (a.base.short v)
  have h := G.tail_access (A:=fun _ => Key) (Places b v) (fun _ => key) f
  have c := (a.base.access v).comp h
  refine (a.pull c).edit
    (q:=fun j : Spots b v => setKeys (q j.i) (z j.i) j.xs)
    (r:=fun j : Spots b v => setKeys (q j.i) (z j.i) (j.x::j.xs))
    ((a.base.x v).pull h) ((a.base.y v).pull h) (fun j => (a.base.has j).1)
    ((t.pull c).same ?_) ?_ (G.tail_code (A:=fun _ => Key) (Places b v) (fun _ => key) f)
  · intro i;simp [id,setKeys]
  · intro i y n;change y ≠ i.x at n;simp [setKeys,n]

theorem Garden.set (a : G.Garden b w) (t : G.Test z)
    (l : G.Roster (A:=fun i => (b i).V) (fun i => (b i).a.v) L)
    (d : G.Fast (fun i => (b i).grove (w i) (p i))) :
    G.Paid (fun i => (b i).grove (w i) (setSites (p i) (z i) (L i))) (fun i => (L i).length) := by
  let f i l := (b i).grove (w i) (setSites (p i) (z i) l)
  let code i x := nat ((b i).a.v x)
  have e : G.Fast (fun i => f i []) := d.same (by intro i;apply Pane.grove_same;intro v _;simp [setSites])
  apply foldLinear (A:=fun i => (b i).V) (L:=L) (code:=code) l.list f e
  have h := G.tail_access L code f
  have c := l.access.comp h
  refine ((a.pull c).toggle (v:=Item.x (L:=L))
    (q:=fun j : Item L => (b j.i).paint (setSites (p j.i) (z j.i) j.xs))
    (l.code.pull h) (t.pull c) (G.tail_code L code f)).same ?_
  intro j
  exact (b j.i).set_one ..

end Ctx
end Planar.SCPU
