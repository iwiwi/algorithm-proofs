module

public import Diameter.Front

@[expose] public section

/-!
# Point queries among a constant number of sites

The running time is linear in the list length and in the cost of
accessing a single distance. Priorities come from the input labels.
-/

namespace Diameter.Polygon

abbrev Scores (V : Type) := Nat → V → Meter Int

variable {V D F : Type}

def choose (w : Scores V) (x : V) (i j : Nat) : Meter Nat :=
  let p := w i x
  let q := w j x
  ⟨if p.out < q.out ∨ (p.out = q.out ∧ i < j) then i else j,p.work+q.work+1⟩

def contest (w : Scores V) (x : V) : List Nat → Meter Nat
  | [] => ⟨0,1⟩
  | [a] => ⟨a,1⟩
  | a::b::s =>
    let t := contest w x (b::s)
    (choose w x a t.out).add (t.work+1)

def tint (w : Scores V) (a b c : Nat) (x : V) : Meter Tint :=
  let k := contest w x [a,b,c]
  ⟨dye a b k.out,k.work+1⟩

namespace Disk

variable {B : Disk V D F} {w : Scores V} {fee a b c d : Nat} {s : Set} {x : V}

def Available (B : Disk V D F) (w : Scores V) (fee : Nat) :=
  ∀ i, i < B.m → ∀ x, (w i x).out = B.δ (B.site i) x ∧ (w i x).work ≤ fee

theorem contest_spec (data : Available B w fee) (S : Live B.m s)
    (xs : List Nat) (active : ∀ i ∈ xs, s i) (ne : xs ≠ []) :
    (contest w x xs).out ∈ xs ∧
    (B.color s x ∈ xs → (contest w x xs).out = B.color s x) ∧
    (contest w x xs).work ≤ 1 + xs.length*(2*fee+2) := by
  induction xs with
  | nil => contradiction
  | cons i xs ih =>
    cases xs with
    | nil =>
      simp only [contest,List.mem_singleton,List.length_singleton]
      exact ⟨trivial,fun h => h.symm,by omega⟩
    | cons j xs =>
      let y := contest w x (j::xs)
      obtain ⟨hit,eq,time⟩ := ih (fun k h => active k (.tail _ h)) (by simp)
      have si := active i (.head _)
      have sj := active y.out (.tail _ hit)
      obtain ⟨vi,ci⟩ := data i (S.1 _ si) x
      obtain ⟨vj,cj⟩ := data y.out (S.1 _ sj) x
      let C := cells B.δ B.site S
      have cost : y.work ≤ 1+(j::xs).length*(2*fee+2) := time
      change (choose w x i y.out).out ∈ i::j::xs ∧
        (B.color s x ∈ i::j::xs → (choose w x i y.out).out = B.color s x) ∧
        y.work+1+(choose w x i y.out).work ≤ 1+(i::j::xs).length*(2*fee+2)
      refine ⟨?_,?_,by rw [List.length_cons,Nat.succ_mul (j::xs).length]; unfold choose; dsimp only; omega⟩
      · unfold choose
        dsimp only
        split
        · exact .head _
        exact .tail _ hit
      intro wins
      simp only [choose,vi,vj]
      by_cases first : B.color s x = i
      · by_cases same : i = y.out
        · rw [←same,first]; split <;> rfl
        have better := C.beats first sj same
        unfold Ahead at better
        rw [ite_eq_left better]
        exact first.symm
      have member := (List.mem_cons.mp wins).resolve_left first
      have ans : y.out = B.color s x := eq member
      have best := C.beats (show C.color x = y.out from ans.symm) si
        (by rw [ans]; exact first)
      have bad := ahead_exclusive best
      unfold Ahead at bad
      rw [ite_eq_right bad]
      exact ans

theorem contest_three (data : Available B w fee) (ab : a < b) (bc : b < c)
    (cm : c < B.m) (x : V) :
    (contest w x [a,b,c]).out = B.color (three a b c) x ∧
    (contest w x [a,b,c]).work ≤ 6*fee+7 := by
  have S := three_live ab bc cm
  obtain ⟨_,p,t⟩ := contest_spec (x:=x) data S [a,b,c]
    (by simp [three]) (by simp)
  simp only [List.length_cons,List.length_nil] at t
  exact ⟨p (by simp only [List.mem_cons,List.not_mem_nil,or_false]; exact B.selected S x),by omega⟩

theorem contest_four (data : Available B w fee) (ab : a < b) (bc : b < c)
    (cd : c < d) (dm : d < B.m) (x : V) :
    (contest w x [a,b,c,d]).out = B.color (four a b c d) x ∧
    (contest w x [a,b,c,d]).work ≤ 8*fee+9 := by
  have S := four_live ab bc cd dm
  obtain ⟨_,p,t⟩ := contest_spec (x:=x) data S [a,b,c,d]
    (by simp [four]) (by simp)
  simp only [List.length_cons,List.length_nil] at t
  exact ⟨p (by simp only [List.mem_cons,List.not_mem_nil,or_false]; exact B.selected S x),by omega⟩

theorem tint_spec (data : Available B w fee) (ab : a < b) (bc : b < c)
    (cm : c < B.m) (x : V) :
    (tint w a b c x).out = B.paint (three a b c) a b x ∧
    (tint w a b c x).work ≤ 6*fee+8 := by
  obtain ⟨p,t⟩ := contest_three data ab bc cm x
  simp only [tint,p,paint]
  exact ⟨trivial,by omega⟩

end Disk
end Diameter.Polygon
