module
public import Planar.SBatch

@[expose] public section

namespace Planar.SCPU
open Cell Credit
variable {A B : Type}

theorem seq_map (g : B → Cell) (h : A → B) (l : List A) :
    seq g (l.map h) = seq (fun x => g (h x)) l := by
  induction l <;> simp_all

def gather (code : A → Cell) (f : A → Nat) : List A → Cell
  | [] => nil
  | x::xs =>
    let t := gather code f xs
    Trie.set t (f x) (pair (code x) (Trie.get t (f x)))

theorem get_gather (code : A → Cell) (f : A → Nat) (L : List A) (j : Nat) :
    Trie.get (gather code f L) j = seq code (L.filter (fun x => decide (f x = j))) := by
  induction L with
  | nil => simp [gather]
  | cons x xs ih =>
    rw [gather,Trie.read_write,List.filter_cons]
    by_cases p : f x = j
    · simp [p,ih]
    · simp [p,Ne.symm p,ih]

namespace Ctx
variable {I : Type} {G : Ctx I} {A B : I → Type}
    {L R : ∀ i, List (A i)} {code : ∀ i, A i → Cell}
    {f : ∀ i, A i → Nat} {k n : I → Nat} {C : I → Cell}

theorem append (xs : G.Fast (fun i => seq (code i) (L i)))
    (ys : G.Fast (fun i => seq (code i) (R i))) :
    G.Paid (fun i => seq (code i) (L i++R i)) (fun i => (L i).length) := by
  let v := fun i (l : List (A i)) => seq (code i) (l++R i)
  apply foldLinear xs v ys
  exact ((G.item_code L code).ext _).pair (G.tail_code L code v)

theorem flatten (xs : G.Fast (fun i => seq (code i) (L i)))
    (z : ∀ i, B i → Cell) (p : ∀ i, A i → List (B i))
    (h : (G.atItem L code).Paid (fun j => seq (z j.i) (p j.i j.x))
        (fun j => (p j.i j.x).length)) :
    G.Paid (fun i => seq (z i) ((L i).flatMap (p i)))
       (fun i => (L i).length + total (fun x => (p i x).length) (L i)) := by
  let v := fun i (l : List (A i)) => seq (z i) (l.flatMap (p i))
  apply foldSum xs v G.null (fun i x => (p i x).length)
  apply (h.pull (tail_access G L code v)).bind
  have a := (tail_code G L code v).ext (fun j => seq (z j.i) (p j.i j.x))
  refine Paid.same (append (A:=fun j : Item L => B j.i)
    (code:=fun j => z j.i) (L:=fun j => p j.i j.x) (R:=fun j => j.xs.flatMap (p j.i))
    (localVal ..) a) ?_
  intro i;simp only [v,List.flatMap_cons]

theorem buildGroups (xs : G.Fast (fun i => seq (code i) (L i)))
    (h : (G.atItem L code).Idx (fun j => f j.i j.x)) :
    G.Paid (fun i => gather (code i) (f i) (L i)) (fun i => (L i).length) := by
  let v := fun i => gather (code i) (f i)
  apply foldLinear xs v G.null
  have x := (G.item_code L code).pull (tail_access G L code v)
  have j := h.pull (tail_access G L code v)
  have y := G.tail_code L code v
  exact y.put j (x.pair (y.get j))

theorem Idx.collect (u : G.Idx n) {v : I → Nat → Cell}
    (a : (atPlace G n).Fast (fun j => v j.i j.j)) :
    G.Paid (fun i => seq (v i) (List.range (n i))) n := by
  apply u.range.bind
  let H := G.extend (fun i => seq nat (List.range (n i)))
  let S := H.atItem (A:=fun _ => Nat) (fun i => List.range (n i)) (fun _ => nat)
  let p (j : Item (A:=fun _ : I => Nat) (fun i => List.range (n i))) : Place n :=
    ⟨j.i,j.x,List.mem_range.mp j.mem⟩
  have r : Access (atPlace G n) S p := ⟨fun _ => rfl,S.here.left.left.pair S.here.right⟩
  exact (mapLinear (A:=fun _ => Nat) (code:=fun _ => nat)
    (L:=fun i => List.range (n i)) H.here.right v (a.pull r)).le (by simp)

theorem Idx.flatRange (u : G.Idx n) (z : ∀ i, B i → Cell) (p : ∀ i, Nat → List (B i))
    (a : (atPlace G n).Paid (fun j => seq (z j.i) (p j.i j.j))
        (fun j => (p j.i j.j).length)) :
    G.Paid (fun i => seq (z i) ((List.range (n i)).flatMap (p i)))
       (fun i => n i + total (fun x => (p i x).length) (List.range (n i))) := by
  apply (u.range.le (t:=fun i => n i + total (fun x => (p i x).length) (List.range (n i)))
    (fun _ => Nat.le_add_right ..)).bind
  let H := G.extend (fun i => seq nat (List.range (n i)))
  let S := H.atItem (A:=fun _ => Nat) (fun i => List.range (n i)) (fun _ => nat)
  let v (j : Item (A:=fun _ : I => Nat) (fun i => List.range (n i))) : Place n :=
    ⟨j.i,j.x,List.mem_range.mp j.mem⟩
  have r : Access (atPlace G n) S v := ⟨fun _ => rfl,S.here.left.left.pair S.here.right⟩
  exact (flatten (A:=fun _ => Nat) (code:=fun _ => nat)
    (L:=fun i => List.range (n i)) H.here.right z p (a.pull r)).le (by simp)

end Ctx
end Planar.SCPU
