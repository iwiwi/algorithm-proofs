module

public import Diameter.SecondPass

@[expose] public section

/-!
# From an edge list to constant-time component lookup
-/

namespace Diameter.Strong

open Planar.QCircuit Planar.Credit

variable {V : Type} {n k : Nat} {I : Index V n} {a : V → List V}
  {s t u : Marks} {xs ys zs : List V} {x y : V} {j : Nat}

open Meter

variable {es : List (V × V)}

def adjacency (I : Index V n) (tail head : V × V → V) (es : List (V × V)) :
    Meter (V → List V) :=
  let g := Scatter.build I tail es
  let h := Slots.store I (fun v => batch (g.out v) (fun e => unit (head e)))
  ⟨Slots.atKey I h.out,g.work+h.work+3⟩

theorem neighbors (I : Index V n) (tail head : V × V → V) (es : List (V × V)) (x y : V) :
    y ∈ (adjacency I tail head es).out x ↔ ∃ e ∈ es, tail e = x ∧ head e = y := by
  simp only [adjacency,Slots.load,batch_mem,Scatter.mem,unit]
  grind

def adjCost (n k m : Nat) := Scatter.fee n k m+(2+5*n+3*m)+3

theorem adj_spec (I : Index V n) (cap : n ≤ 2^k) (tail head : V × V → V)
    (es : List (V × V)) :
    let r := adjacency I tail head es
    total (fun x => (r.out x).length) I.list ≤ es.length ∧ r.work ≤ adjCost n k es.length := by
  let g := Scatter.build I tail es
  have w := Scatter.unique I tail es I.unique
  refine ⟨?_,Nat.add_le_add_right (Nat.add_le_add (Scatter.cost cap ..) ?_) _⟩
  · simpa only [adjacency,Slots.load,batch_length] using w
  simp only [Slots.store,add_work,array,I.length,batch,unit,total_const,total_add,total_scale]
  omega

def finish (I : Index V n) (s : Marks) (x : V) : Meter Nat :=
  let q := s.key (I.key x).val
  ⟨q.out.getD 0,q.work+1⟩

def label (I : Index V n) (es : List (V × V)) : Meter (Nat × (V → Nat)) :=
  let a := adjacency I Prod.fst Prod.snd es
  let b := adjacency I Prod.snd Prod.fst es
  let r := two I a.out b.out es.length
  let t := Slots.store I (finish I r.out.1)
  ⟨(r.out.2,Slots.atKey I t.out),a.work+b.work+r.work+t.work+5⟩

def fee (n k m : Nat) :=
  adjCost n k m+adjCost n k m+twoFee n m k+(2+(k+2+4)*n)+5

structure Numbering (es : List (V × V)) (j : Nat) (no : V → Nat) : Prop where
  bounded : ∀ x, no x < j
  dense : ∀ i, i < j → ∃ x, no x = i
  mono : ∀ x y, (x,y) ∈ es → no x ≤ no y
  together : ∀ x y, no x = no y → ∀ C : V → Prop, C x →
    (∀ u v, (u,v) ∈ es → C u → C v) → C y

theorem Numbering.size {no : V → Nat} (p : Numbering es j no) (I : Index V n) : j ≤ n := by
  have sub : List.range j ⊆ I.list.map no := by
    intro i m
    obtain ⟨v,e⟩ := p.dense i (List.mem_range.mp m)
    exact List.mem_map.mpr ⟨v,I.all _,e⟩
  simpa [I.length] using List.nodup_range.length_le_of_subset sub

theorem label_spec (I : Index V n) (es : List (V × V)) (cap : n ≤ 2^k) :
    let r := label I es
    Numbering es r.out.1 r.out.2 ∧ r.work ≤ fee n k es.length := by
  let a := adjacency I Prod.fst Prod.snd es
  let b := adjacency I Prod.snd Prod.fst es
  let r := two I a.out b.out es.length
  have ma (x y : V) : y ∈ a.out x ↔ (x,y) ∈ es := by simp [a,neighbors]
  have mb (x y : V) : y ∈ b.out x ↔ (y,x) ∈ es := by
    simp [b,neighbors]; grind
  obtain ⟨sa,ca⟩ := adj_spec I cap Prod.fst Prod.snd es
  obtain ⟨sb,cb⟩ := adj_spec I cap Prod.snd Prod.fst es
  have tr : Transpose a.out b.out := fun x y => (mb _ _).trans (ma _ _).symm
  obtain ⟨ok,full,c⟩ := two_spec cap tr sa sb
  have exactAt (x) : color I r.out.1 x = some ((label I es).out.2 x) := by
    simp only [label,Slots.load]
    change color _ _ _ = some ((color I r.out.1 x).getD 0)
    cases q : color I r.out.1 x with
    | none => exact (full x q).elim
    | some => rfl
  refine ⟨⟨fun x => ok.bounded _ _ (exactAt x),?_,?_,?_⟩,?_⟩
  · intro i hi
    obtain ⟨x,p⟩ := ok.dense _ hi
    exact ⟨x,Option.some.inj ((exactAt x).symm.trans p)⟩
  · intro x y m
    obtain ⟨v,p,l⟩ := ok.mono x y ((ma _ _).mpr m) _ (exactAt y)
    rwa [Option.some.inj (p.symm.trans (exactAt x))] at l
  · intro x y eq C h e
    exact ok.same _ _ _ ((exactAt x).trans (congrArg some eq)) (exactAt y)
      C h (fun u p v m => e u v ((ma _ _).mp m) p)
  refine Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ca cb) c)
    (Slots.cost _ ?_)) _
  intro x
  exact Nat.add_le_add_right (Trie.key_cost _ (Nat.lt_of_lt_of_le (I.key x).isLt cap)) _

end Diameter.Strong
