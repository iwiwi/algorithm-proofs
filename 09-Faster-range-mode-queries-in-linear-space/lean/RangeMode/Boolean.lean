module

public import RangeMode.HardInput

@[expose] public section

/-!
Reduction from a rectangular Boolean product to one static array.
We insert one complete permutation in the middle so even empty rows
or columns give legal queries. Blocks use one predicate per row or
column. The order inside a positive or negative part is arbitrary
for the argument. -/

namespace RangeMode.BMM

abbrev Vec := Nat → Bool
abbrev Matrix := Nat → Vec

def positive (d : Nat) (v : Vec) := (List.range d).filter v
def negative (d : Nat) (v : Vec) := (List.range d).filter fun k => !(v k)
def row (d : Nat) (v : Vec) := negative d v ++ positive d v
def col (d : Nat) (v : Vec) := positive d v ++ negative d v

theorem col_perm (d : Nat) (v : Vec) : (col d v).Perm (List.range d) :=
  List.filter_append_perm v (List.range d)

theorem row_perm (d : Nat) (v : Vec) : (row d v).Perm (List.range d) :=
  List.perm_append_comm.trans (col_perm d v)

theorem sizes (d : Nat) (v : Vec) :
    (negative d v).length + (positive d v).length = d := by
  simpa [row] using (row_perm d v).length_eq

theorem full_len {d : Nat} {f : Nat → List Nat}
    (hf : ∀ i, (f i).Perm (List.range d)) (L : List Nat) :
    (L.flatMap f).length = L.length*d := by
  induction L with
  | nil => simp
  | cons i L ih =>
    simp only [List.flatMap_cons,List.length_append,(hf i).length_eq,
      List.length_range,List.length_cons,ih,Nat.succ_mul,Nat.add_comm d]

theorem full_count {d : Nat} {f : Nat → List Nat}
    (hf : ∀ i, (f i).Perm (List.range d)) (L : List Nat) (k : Nat) :
    (L.flatMap f).count k = L.length * (List.range d).count k := by
  induction L with
  | nil => simp
  | cons i L ih =>
    simp only [List.flatMap_cons,List.count_append,(hf i).count_eq,
      List.length_cons,ih,Nat.succ_mul,Nat.add_comm ((List.range d).count k)]

def tail (u i : Nat) := (List.range (u-(i+1))).map fun x => i+1+x

theorem split {i u : Nat} (hi : i < u) (f : Nat → List Nat) :
    (List.range u).flatMap f =
      (List.range i).flatMap f ++ f i ++ (tail u i).flatMap f := by
  have ht : List.range u = (List.range i ++ [i]) ++ tail u i := by
    unfold tail
    rw [← List.range_succ, ← List.range_add, Nat.add_sub_of_le hi]
  rw [ht,List.flatMap_append,List.flatMap_append]
  simp

structure Problem where
  d : Nat
  a : Nat
  b : Nat
  X : Matrix
  Y : Matrix
  pad : Nat

namespace Problem
variable (P : Problem)

def R (i : Nat) := row P.d (P.X i)
def C (j : Nat) := col P.d (P.Y j)
def array := (List.range P.a).flatMap P.R ++ List.range P.d ++
    (List.range P.b).flatMap P.C ++ List.replicate P.pad 0
def start (i : Nat) := i*P.d + (negative P.d (P.X i)).length
def stop (j : Nat) := (P.a+1+j)*P.d + (positive P.d (P.Y j)).length

def before (i : Nat) := (List.range i).flatMap P.R ++ negative P.d (P.X i)
def middle (i j : Nat) := (tail P.a i).flatMap P.R ++ List.range P.d ++
    (List.range j).flatMap P.C
def segment (i j : Nat) := positive P.d (P.X i) ++ P.middle i j ++ positive P.d (P.Y j)
def after (j : Nat) := negative P.d (P.Y j) ++ (tail P.b j).flatMap P.C ++ List.replicate P.pad 0

theorem Rperm (i : Nat) : (P.R i).Perm (List.range P.d) := row_perm _ _
theorem Cperm (j : Nat) : (P.C j).Perm (List.range P.d) := col_perm _ _

theorem array_length : P.array.length = (P.a+1+P.b)*P.d + P.pad := by
  simp only [array,List.length_append,full_len P.Rperm,full_len P.Cperm,
    List.length_range,List.length_replicate,Nat.add_mul,Nat.one_mul]

theorem decompose {i j : Nat} (hi : i < P.a) (hj : j < P.b) :
    P.array = P.before i ++ P.segment i j ++ P.after j := by
  rw [array,split hi P.R,split hj P.C]
  simp only [before,segment,middle,after,R,C,row,col,List.append_assoc]

theorem before_length (i : Nat) : (P.before i).length = P.start i := by
  simp only [before,start,List.length_append,full_len P.Rperm,List.length_range]

theorem segment_length {i : Nat} (hi : i < P.a) (j : Nat) :
    (P.before i).length + (P.segment i j).length = P.stop j := by
  have hv := sizes P.d (P.X i)
  have ha : i * P.d + P.d + (P.a-(i+1))*P.d = P.a*P.d := by
    rw [← Nat.succ_mul,← Nat.add_mul,Nat.add_sub_of_le hi]
  simp only [before_length,start,stop,segment,middle,List.length_append,
    full_len P.Rperm, full_len P.Cperm,tail,List.length_map,
    List.length_range,Nat.add_mul,Nat.one_mul]
  omega

theorem valid {i j : Nat} (hd : 0 < P.d) (hi : i < P.a) (hj : j < P.b) :
    P.start i < P.stop j ∧ P.stop j ≤ P.array.length := by
  rw [P.decompose hi hj,← P.segment_length hi,← P.before_length,List.length_append,
    List.length_append]
  simp only [segment,middle,List.length_append,List.length_range]
  omega

theorem segment_eq {i j : Nat} (hi : i < P.a) (hj : j < P.b) :
    slice P.array (P.start i) (P.stop j) = P.segment i j := by
  rw [P.decompose hi hj,← P.segment_length hi,← P.before_length,Probe.extract]

theorem middle_count (i j k : Nat) :
    (P.middle i j).count k =
    ((P.a-(i+1))+1+j) * (List.range P.d).count k := by
  simp only [middle,List.count_append,full_count P.Rperm,full_count P.Cperm,
    tail,List.length_map,List.length_range,Nat.add_mul,Nat.one_mul]

def witness (i j z : Nat) := z < P.d ∧ P.X i z = true ∧ P.Y j z = true

/-- A single answer supplies a witness whenever the entry is one.
There is no need to get the frequency or a specific tie order. -/
theorem reduction {i j z : Nat} (hi : i < P.a) (hj : j < P.b)
    (ha : Exact P.array (P.start i) (P.stop j) z) :
    (∃ k, P.witness i j k) ↔ P.witness i j z := by
  refine ⟨?_,fun h => ⟨z,h⟩⟩
  rintro ⟨k,hk,hx,hy⟩
  have hl := ha.2.2.2 k
  rw [P.segment_eq hi hj] at hl
  simp only [segment,List.count_append,middle_count] at hl
  have hm : (List.range P.d).count k = 1 :=
    Nat.le_antisymm (Probe.at_most_one List.nodup_range _)
      (List.count_pos_iff.mpr (List.mem_range.mpr hk))
  have hu := Nat.mul_le_mul_left (P.a-(i+1)+1+j)
    (Probe.at_most_one (List.nodup_range (n := P.d)) z)
  unfold positive at hl
  rw [List.count_filter hx,List.count_filter hy,hm] at hl
  have ax := Probe.at_most_one ((List.nodup_range (n := P.d)).filter (P.X i)) z
  have ay := Probe.at_most_one ((List.nodup_range (n := P.d)).filter (P.Y j)) z
  have bx := List.mem_filter.mp (List.count_pos_iff.mp
    (show 0 < ((List.range P.d).filter (P.X i)).count z by omega))
  have by' := List.mem_filter.mp (List.count_pos_iff.mp
    (show 0 < ((List.range P.d).filter (P.Y j)).count z by omega))
  exact ⟨List.mem_range.mp bx.1,bx.2,by'.2⟩

end Problem
end RangeMode.BMM
