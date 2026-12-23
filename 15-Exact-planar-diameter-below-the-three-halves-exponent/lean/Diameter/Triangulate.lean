module

public import Diameter.Join

@[expose] public section

/-!
# The entire polygon recursion

Single sites contribute no edges. On longer intervals, an ordered
four-site decision and the interval-family laws suffice for the join.
-/

namespace Diameter.Polygon

abbrev Intervals := Nat → Nat → Edges

structure Family (S : Intervals) (size : Nat) (q : Test) (fee : Nat) : Prop where
  filled : ∀ {l r}, l < r → r < size → Filled (S l r)
  rim : ∀ {l r}, l < r → r < size → S l r l r
  join : ∀ {l m r}, l ≤ m → m < r → r < size →
    Merge (S l r) (S l m) (S (m+1) r) l m r q fee

def init (a b : Nat) (t : Tree) : Stack := if a = b then [] else [(b,t)]

def build (q : Test) : Nat → Nat → Nat → Meter Tree
  | 0, _, _ => ⟨.leaf,1⟩
  | h+1, l, r =>
    if l = r then ⟨.leaf,1⟩ else
      let m := (l+r)/2
      let g := build q h l m
      let t := build q h (m+1) r
      (join q (2*(r-l)+1) l r (init l m g.out) (init r (m+1) t.out)).add
        (g.work+t.work+1)

def edges (q : Test) (size : Nat) : Meter (List (Nat × Nat)) :=
  if size ≤ 1 then ⟨[],1⟩ else
    let t := build q (depth (size-1)) 0 (size-1)
    (t.out.dump 0 (size-1) []).add (t.work + depth (size-1) + 1)

variable {S : Intervals} {q : Test} {size fee l m r h : Nat}

theorem build_spec (F : Family S size q fee) (le : l ≤ r) (hi : r < size)
    (height : r-l < 2^h) :
    (l < r → Fits (S l r) l r (build q h l r).out) ∧
    (build q h l r).work ≤ (r-l+1) * (h*(6*fee+12)+1) := by
  induction h generalizing l r with
  | zero =>
    have : l = r := by simp at height; omega
    subst r
    simp [build]
  | succ h ih =>
    rw [build]
    split
    · rename_i eq
      subst r
      simp
    rename_i ne
    rw [Nat.pow_succ] at height
    let m := (l+r)/2
    have lm : l ≤ m := by unfold m; omega
    have mr : m < r := by unfold m; omega
    have lr : l < r := by omega
    obtain ⟨green,cost₁⟩ := ih lm (by omega) (by unfold m; omega)
    obtain ⟨red,cost₂⟩ := ih (l:=m+1) (by omega) hi (by unfold m; omega)
    have left : Green (S l r) (S l m) m l (init l m (build q h l m).out) := by
      unfold init
      split
      · rename_i e
        rw [e]
        exact .nil
      exact .cons (green (by omega)) (fun _ _ u _ => u) .nil
    have right : Red (S l r) (S (m+1) r) m r (init r (m+1) (build q h (m+1) r).out) := by
      unfold init
      split
      · rename_i e
        rw [e]
        exact .nil
      exact .cons (red (by omega)) (fun _ u _ _ => u) .nil
    have := left.size
    have := right.size
    obtain ⟨ok,cost₃⟩ := join_spec (n:=2*(r-l)+1) (F.join lm mr hi)
      (Nat.le_refl _) (Nat.le_refl _) left right (F.rim lr hi) (by omega)
    refine ⟨fun _ => ok,?_⟩
    simp only [Meter.add_work]
    have decomp : r-l+1 = (m-l+1)+(r-(m+1)+1) := by omega
    have subtotal :
        (build q h l m).work+(build q h (m+1) r).work ≤ (r-l+1)*(h*(6*fee+12)+1) := by
      rw [decomp,Nat.add_mul]
      exact Nat.add_le_add cost₁ cost₂
    have bound : (2*(r-l)+1)*(3*fee+5) ≤ (r-l+1)*(6*fee+11) := by
      have aux := Nat.mul_le_mul_right (3*fee+5) (show 2*(r-l)+1 ≤ (r-l+1)*2 by omega)
      rw [Nat.mul_assoc] at aux
      exact Nat.le_trans aux (Nat.mul_le_mul_left _ (by omega))
    rw [Nat.succ_mul h, Nat.add_right_comm (h*(6*fee+12)), Nat.mul_add]
    have more : (r-l+1)*(6*fee+12) = (r-l+1)*(6*fee+11) + (r-l+1) :=
      Nat.mul_succ _ _
    change (build q h l m).work+(build q h (m+1) r).work+1+
      (join q (2*(r-l)+1) l r (init l m (build q h l m).out)
        (init r (m+1) (build q h (m+1) r).out)).work ≤ _
    omega

theorem edges_spec (F : Family S size q fee) :
    (∀ i j, (i,j) ∈ (edges q size).out ↔ i < j ∧ j < size ∧ S 0 (size-1) i j) ∧
    (edges q size).out.length ≤ 2*size ∧
    (edges q size).work ≤ size*(depth (size-1)*(6*fee+12)+1) + 2*size + depth (size-1)+1 := by
  by_cases small : size ≤ 1
  · simp only [edges,small,ite_true,List.not_mem_nil]
    refine ⟨fun i j => ⟨(fun h => h.elim),fun ⟨a,b,_⟩ => by omega⟩,by simp,by omega⟩
  have lt : 0 < size-1 := by omega
  obtain ⟨f,w⟩ := build_spec F (Nat.zero_le _) (show size-1 < size by omega)
    (by simpa using depth_lt (size-1))
  have t := f lt
  have := t.size
  obtain ⟨work,len,all⟩ := t.dump_spec (F.filled lt (by omega)) []
  rw [show size-1-0+1 = size by omega] at w
  simp only [edges,small,ite_false,Meter.add_work,Meter.add_out]
  refine ⟨fun i j => ?_,by simp only [List.length_nil] at len; omega,by omega⟩
  rw [all]
  simp only [Nat.zero_le,true_and,List.not_mem_nil,or_false]
  rw [show j ≤ size-1 ↔ j < size by omega]

end Diameter.Polygon
