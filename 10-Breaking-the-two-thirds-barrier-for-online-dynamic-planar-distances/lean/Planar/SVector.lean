module
public import Planar.SSolve

@[expose] public section

namespace Planar.SCPU
open Cell

namespace Vector
variable {V : Type} {l : List V} {code : V → Cell} {j : Nat}

def array (code : V → Cell) : List V → Cell
  | [] => nil
  | x::xs => Trie.set (array code xs) xs.length (code x)

def pack (code : V → Cell) (xs : List V) := pair (nat xs.length) (array code xs)

theorem read (j : Nat) (l : List V) (code : V → Cell) (h : j < l.length) :
    Trie.get (array code l) (l.length-(j+1)) = code l[j] := by
  induction l generalizing j with
  | nil => simp at h
  | cons x xs ih =>
    rw [array,Trie.read_write,List.length_cons]
    cases j with
    | zero => simp
    | succ j =>
      simp only [List.length_cons] at h
      rw [ite_eq_right (by omega),show xs.length+1-(j+1+1) = xs.length-(j+1) by omega]
      exact ih j (by omega)

theorem via {v : V} (h : l[j]? = some v) (code : V → Cell) :
    Trie.get (array code l) (l.length-(j+1)) = code v := by
  obtain ⟨m,rfl⟩ := List.getElem?_eq_some_iff.mp h
  exact read j l code m

theorem space {M : Nat} (bound : ∀ v ∈ l, (code v).weight ≤ M) :
    (array code l).weight ≤ l.length*(2*Trie.depth l.length+1+M) := by
  induction l with
  | nil => simp [array,weight]
  | cons x xs ih =>
    rw [array,List.length_cons,Nat.succ_mul]
    have j : Trie.depth xs.length ≤ Trie.depth (xs.length+1) := log_mon (Nat.le_succ _)
    apply Nat.le_trans (Trie.set_size ..)
    exact Nat.add_le_add
      (Nat.le_trans (ih fun x m => bound _ (List.mem_cons_of_mem _ m))
        (Nat.mul_le_mul_left _ (by omega)))
      (by have := bound x List.mem_cons_self;omega)

theorem map {A : Type} (d : A → Cell) (f : V → A) (l : List V) :
    array d (l.map f) = array (fun v => d (f v)) l := by
  induction l <;> simp_all [array]

theorem pack_map {A : Type} (d : A → Cell) (f : V → A) (l : List V) :
    pack d (l.map f) = pack (fun v => d (f v)) l := by simp [pack,map]

end Vector

namespace Ctx
variable {I J : Type} {G : Ctx I} {H : Ctx J} {f : J → I} {A : I → Type}
    {L : ∀ i, List (A i)} {code : ∀ i, A i → Cell} {k n : I → Nat} {x : ∀ i, A i}

theorem Idx.sides {p : I → Bool} (t : G.Test p)
    (l : (G.on (fun i => p i = true)).Idx (fun i => k i))
    (r : (G.on (fun i => p i = false)).Idx (fun i => k i)) :
    G.Idx k := ⟨Ctx.sides t l.1 r.1,Count.cases p l.2 r.2⟩
theorem Num.sides {p : I → Bool} {x : I → Int} (t : G.Test p)
    (l : (G.on (fun i => p i = true)).Num (fun i => x i))
    (r : (G.on (fun i => p i = false)).Num (fun i => x i)) :
    G.Num x := ⟨Ctx.sides t l.1 r.1,Small.cases (t:=fun i => bits (x i)) p l.2 r.2⟩
theorem Opt.sides {p : I → Bool} {x : I → Option Nat} (t : G.Test p)
    (l : (G.on (fun i => p i = true)).Opt (fun i => x i))
    (r : (G.on (fun i => p i = false)).Opt (fun i => x i)) :
    G.Opt x := ⟨Ctx.sides t l.rep r.rep,Count.cases p l.bound r.bound⟩

structure Vec (G : Ctx I) {A : I → Type} (code : ∀ i, A i → Cell)
    (L : ∀ i, List (A i)) : Prop where
  rep : G.Fast (fun i => Vector.pack (code i) (L i))
  bound : G.Count (fun i => (L i).length)

theorem pack (l : G.Fast (fun i => seq (code i) (L i))) (q : G.Count (fun i => (L i).length)) :
    G.Paid (fun i => Vector.pack (code i) (L i)) (fun i => (L i).length) := by
  let v := fun i => Vector.pack (code i)
  apply foldLinear l v ((Idx.const G 0).1.pair G.null)
  let H := G.withTail L code v
  have y := G.tail_code L code v
  have u := (G.item_code L code).ext (fun j => v j.i j.xs)
  have n : H.Idx (fun j => j.xs.length) :=
    ⟨y.left,(q.use (Item.i (L:=L))).mono (fun j => j.tail.length_le)⟩
  exact n.increment.1.pair (y.right.put n u)

theorem Vec.pull (v : G.Vec code L) (q : Access G H f) :
    H.Vec (A:=fun j => A (f j)) (fun j => code (f j)) (fun j => L (f j)) :=
  ⟨v.rep.pull q,v.bound.pull q⟩
theorem Vec.size (v : G.Vec code L) : G.Idx (fun i => (L i).length) :=
  ⟨v.rep.left,v.bound⟩
theorem Vec.get (v : G.Vec code L) (j : G.Idx k) (m : ∀ i, (L i)[k i]? = some (x i)) :
    G.Fast (fun i => code i (x i)) :=
  (v.rep.right.get (v.size.sub j.increment)).same (fun i => Vector.via (m i) _)
theorem Vec.read (v : G.Vec code L) (j : G.Idx k) (m : ∀ i, k i < (L i).length) :
    G.Fast (fun i => code i ((L i)[k i]'(m i))) :=
  (v.rep.right.get (v.size.sub j.increment)).same (fun i => Vector.read _ _ _ (m i))

theorem Vec.lookup (v : G.Vec code L) (j : G.Idx k) (d : G.Fast (fun i => code i (x i))) :
    G.Fast (fun i => code i ((L i)[k i]?.getD (x i))) := by
  apply Fast.same (cond (j.lt v.size) (v.rep.right.get (v.size.sub j.increment)) d)
  intro i
  by_cases a : k i < (L i).length
  · simp [a,Vector.pack,Vector.read _ _ _ a]
  · simp [a]

theorem Vec.list (v : G.Vec code L) :
    G.Paid (fun i => seq (code i) (L i)) (fun i => (L i).length) := by
  let f := fun i (j : Nat) => (L i)[j]?.elim nil (code i)
  have a := v.pull (atPlace_access G (fun i => (L i).length))
  have b := a.read (atPlace_idx v.bound) (fun j => j.below)
  apply Paid.same (v.size.collect (v:=f) (b.same ?_))
  · intro i
    have aux : ∀ l : List (A i), seq (fun j => l[j]?.elim nil (code i)) (List.range l.length) =
        seq (code i) l := by
      intro l
      induction l with
      | nil => rfl
      | cons x xs ih =>
        rw [List.length_cons,List.range_succ_eq_map,cons,seq_map,cons]
        exact congrArg (pair (code i x)) ih
    exact aux _
  · intro j;simp [f,List.getElem?_eq_getElem j.below]

end Ctx
end Planar.SCPU
