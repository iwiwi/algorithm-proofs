module
public import Reach.PromoScan

@[expose] public section

/-! A quadratic table in the number of edited home vertices. Its size is independent of the boundary width. -/
namespace Reach.Promote
open Alg Gap Contours Sweeps
variable {i j k n m x y p a b d : Nat} {L B : List Nat} {E F : Wave.Arcs}
  {pos : Nat → Nat} {G : Rel Nat} {T : PredV Nat} {c : Frame Nat}
  {u : Bool} {P Q : Nat → Bool}

def square (B : List Nat) : Wave.Arcs := B.flatMap fun x => B.map fun y => (x,y)

theorem in_square : (x,y) ∈ square B ↔ x ∈ B ∧ y ∈ B := by
  simp [square]

theorem square_len (B : List Nat) : (square B).length ≤ B.length*B.length :=
  Contours.flat_bound _ _ _ (fun _ _ => Nat.le_of_eq (List.length_map _))

theorem bands_eq (E B pos n) :
    bands E B pos n = (square B).map (fun r => band E B pos n r.1 r.2) := by
  simp [bands,square,List.map_flatMap,Function.comp_def]

def squareCost (B : List Nat) := B.length*B.length + B.length
def fee (E : Wave.Arcs) (B : List Nat) (n : Nat) :=
  (squareCost B + 1)*(sweep E B n + 1)
def size (B : List Nat) (n : Nat) := squareCost B + n

theorem sweep_le (E B n) : sweep E B n ≤ fee E B n :=
  Nat.le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

theorem square_le (E B n) : squareCost B ≤ fee E B n :=
  Nat.le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

theorem price_bound (E B n) :
    tally (fun _ => sweep E B n) (square B) ≤ fee E B n := by
  rw [tally_const,fee]
  apply Nat.mul_le_mul_right
  exact Nat.le_trans (square_len B) (by unfold squareCost; omega)

def direct (E : Wave.Arcs) (B : List Nat) :=
  (square B).filter fun t => Wave.reach E t.1 t.2

def pathWire (E : Wave.Arcs) (B : List Nat) : Hub.Wiring :=
  (direct E B,B.map fun y => (y,y))

theorem path_iff : Hub.link (pathWire E B) x y ↔
    x ∈ B ∧ y ∈ B ∧ Path (Wave.arc E) x y := by
  simp only [Hub.link,pathWire,direct,List.mem_filter,in_square,Wave.reach_spec,List.mem_map]
  constructor
  · rintro ⟨i,⟨⟨s,t⟩,e⟩,v,_,a⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj a
    exact ⟨s,t,e⟩
  rintro ⟨s,t,e⟩
  exact ⟨y,⟨⟨s,t⟩,e⟩,y,t,rfl⟩

end Reach.Promote
