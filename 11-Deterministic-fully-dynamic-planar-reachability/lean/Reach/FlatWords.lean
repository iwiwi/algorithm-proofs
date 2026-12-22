module
public import Reach.WaveRun

@[expose] public section

/-! A reserved flat interval for the input and for reclaiming the heap at phase boundaries. -/
namespace Reach.Word
open Model
variable {w s t u i j k n : Nat} {M N Q : Mem} {p : Code}
variable {f g : Block} {a b c : Nat} {op : BOp}
variable {lo a b c e i j p q r x0 y0 z0 : Nat} {x y z : Data} {d h : Term}
variable {D : Nat} {L R : List (Nat × Nat)}

def flatten (L : List (Nat × Nat)) := L.flatMap (fun z => [z.1,z.2])
def raw {n : Nat} (L : List (Fin n × Fin n)) := L.map fun z => (z.1.val,z.2.val)

def Flat (M : Mem) (a : Nat) (r : List Nat) :=
  ∀ i (h : i < r.length), M (a+i) = r[i]

theorem flat_empty (M : Mem) (a : Nat) : Flat M a [] := by
  intro i h; contradiction

theorem Flat.same {l : List Nat} (k : Flat M a l)
    (h : ∀ i, a ≤ i → i < a+l.length → N i = M i) : Flat N a l := by
  intro i t; rw [h _ (by omega) (by omega),k _ t]

theorem Flat.cut {l r : List Nat} (k : Flat M a (l++r)) :
    Flat M a l ∧ Flat M (a+l.length) r := by
  constructor
  · intro i h; rw [k _ (by rw [List.length_append]; omega),List.getElem_append_left h]
  intro i h
  have t : l.length + i < (l++r).length := by simpa
  rw [Nat.add_assoc,k _ t,List.getElem_append_right (by omega)]
  simp

theorem Flat.combine {l r : List Nat} (k : Flat M a l) (m : Flat M (a+l.length) r) :
    Flat M a (l++r) := by
  intro i h
  by_cases z : i < l.length
  · rw [k _ z,List.getElem_append_left z]
  have q : i-l.length < r.length := by rw [List.length_append] at h; omega
  rw [List.getElem_append_right (by omega)]
  exact (show M (a+i) = M (a+l.length+(i-l.length)) from congrArg M (by omega)).trans (m _ q)

theorem flat_single {v : Nat} (e : M a = v) : Flat M a [v] := by
  intro i h
  cases i with
  | zero => exact e
  | succ i => simp at h

theorem flat_two {x y : Nat} (h : M a = x) (k : M (a+1) = y) : Flat M a [x,y] :=
  (flat_single h).combine (flat_single k)

theorem flat_len (L : List (Nat × Nat)) : (flatten L).length = 2*L.length := by
  induction L with
  | nil => rfl
  | cons z L ih =>
    change ([z.1,z.2] ++ flatten L).length = _
    rw [List.length_append,ih,List.length_cons]; simp; omega

theorem flatten_append (L R : List (Nat × Nat)) :
    flatten (L++R) = flatten L ++ flatten R := by simp [flatten]

theorem raw_length (A : List (Fin n × Fin n)) : (raw A).length = A.length := List.length_map _

theorem raw_eq (A : List (Fin n × Fin n)) :
    flatten (raw A) = A.flatMap (fun z => [z.1.val,z.2.val]) := by
  induction A <;> simp_all [flatten,raw]

theorem input_flat (A : List (Fin n × Fin n)) :
    Flat (input A) 5 (flatten (raw A)) ∧ input A 3 = n ∧ input A 4 = A.length := by
  rw [raw_eq]
  refine ⟨?_,rfl,rfl⟩
  intro i h
  unfold input
  rw [List.getElem?_append_right (by simp)]
  simp [List.getElem?_eq_getElem h]

theorem input_safe (A : List (Fin n × Fin n)) (h : n < 2^w) (l : A.length < 2^w) :
    Safe w (input A) := by
  intro i
  unfold input
  cases e : ([0,0,0,n,A.length] ++ A.flatMap (fun z => [z.1.val,z.2.val]))[i]? with
  | none => exact Nat.pow_pos (by decide)
  | some x =>
    have m := List.mem_of_getElem? e
    rcases List.mem_append.mp m with a|a
    · simp at a; change x < _; omega
    obtain ⟨z,_,k⟩ := List.mem_flatMap.mp a
    simp at k; change x < _; omega

end Reach.Word
