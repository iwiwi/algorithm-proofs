module
public import Planar.SRounds

@[expose] public section

namespace Planar.SCPU

open Cell Planar.Credit

namespace Trie

def array (n : Nat) (f : Nat → Cell) := pack (List.range n).reverse f

theorem grow (n : Nat) (f : Nat → Cell) :
    array (n+1) f = set (array n f) n (f n) := by
  simp only [array,List.range_succ,List.reverse_append,List.reverse_cons,List.reverse_nil]
  rfl

theorem entry {k n} (f : Nat → Cell) (p : k < n) :
    get (array n f) k = f k := by simp [array,get_from,p]

theorem write {k n} (f g : Nat → Cell) (p : k < n) (other : ∀ j, j < n → j ≠ k → f j = g j) :
    set (array n f) k (g k) = array n g :=
  edit_from _ _ _ k (by simpa using p) ((List.reverse_perm _).nodup_iff.mpr List.nodup_range)
    (fun j m => other j (by simpa using m))

theorem space (n : Nat) (f : Nat → Cell) (B : Nat) (small : ∀ j, j < n → (f j).weight ≤ B) :
    (array n f).weight ≤ n*(2*depth n+1+B) := by
  induction n with
  | zero => simp [array,pack,weight]
  | succ k ih =>
    rw [grow,Nat.succ_mul]
    have up : depth k ≤ depth (k+1) := log_mon (Nat.le_succ _)
    exact Nat.le_trans (set_size _ _ _) (Nat.add_le_add (Nat.le_trans
      (ih (fun _ p => small _ (Nat.lt_succ_of_lt p))) (Nat.mul_le_mul_left _ (by omega)))
        (by have := small k (Nat.lt_succ_self _);omega))

end Trie

universe u
namespace Ctx
variable {I : Type u} {G : Ctx I} {n a : I → Nat} {f : I → Nat → Cell}

theorem Idx.increment (p : G.Idx a) : G.Idx (fun i => a i+1) := p.add (Idx.const G 1)

theorem Idx.range (p : G.Idx n) :
    G.Paid (fun i => seq nat (List.range (n i))) n := by
  let f := fun i (k : Nat) => seq nat (List.range' (n i-k) k)
  have h : G.Paid (fun i => f i (n i)) n := by
    apply linear p f G.null
    let H := withPrev G n f
    have m : H.Idx (fun v => n v.i) := p.pull (withPrev_access ..)
    have j : H.Idx Place.j := withPrev_idx p.2 f
    apply Fast.same ((m.sub j.increment).1.pair (withPrev_cell G n f))
    intro r
    have u := r.below
    unfold f
    rw [List.range'_succ,cons,show n r.i-(r.j+1)+1 = n r.i-r.j by omega]
  exact h.same (by intro i; simp [f,List.range_eq_range'])

theorem Idx.array (p : G.Idx n)
    (q : (atPlace G n).Fast (fun v => f v.i v.j)) :
    G.Paid (fun i => Trie.array (n i) (f i)) n := by
  let z := fun i j => Trie.array j (f i)
  apply linear p z G.null
  let H := withPrev G n z
  have a : H.Fast (fun v => f v.i v.j) := q.ext _
  have h := (withPrev_cell G n z).put (withPrev_idx p.2 z) a
  exact h.same (fun _ => (Trie.grow ..).symm)

theorem atPlace_work (p : G.Idx n) (w : I → Nat → Nat)
    (q : (atPlace G n).Paid (fun v => f v.i v.j) (fun v => w v.i v.j)) :
    G.Paid (fun i => Trie.array (n i) (f i))
      (fun i => n i + total (w i) (List.range (n i))) := by
  let z := fun i j => Trie.array j (f i)
  apply rounds p z w G.null
  let H := withPrev G n z
  have h : Access (atPlace G n) H id := ⟨fun _ => rfl,H.here.left⟩
  apply (q.pull h).finish
  apply Fast.same
    (((withPrev_cell G n z).ext _).put ((withPrev_idx p.2 z).ext _) (localVal _ _))
  intro r;exact (Trie.grow ..).symm

theorem Fast.read (h : G.Fast (fun i => Trie.array (n i) (f i)))
    (k : G.Idx a) (small : ∀ i, a i < n i) :
    G.Fast (fun i => f i (a i)) := (h.get k).same (fun i => Trie.entry _ (small i))

theorem Fast.write (h : G.Fast (fun i => Trie.array (n i) (f i)))
    (k : G.Idx a) (small : ∀ i, a i < n i) {g : I → Nat → Cell}
    (value : G.Fast (fun i => g i (a i)))
    (other : ∀ i j, j < n i → j ≠ a i → f i j = g i j) :
    G.Fast (fun i => Trie.array (n i) (g i)) :=
  (h.put k value).same (fun i => Trie.write _ _ (small i) (other i))

end Ctx
end Planar.SCPU
