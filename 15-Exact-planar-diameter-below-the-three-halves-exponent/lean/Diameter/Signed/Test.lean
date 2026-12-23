module

public import Diameter.Signed.Compare

@[expose] public section

/-!
# Detecting an infinite diameter using just the present darts
-/

namespace Diameter.Signed

open Planar.QCircuit Planar.Credit Meter

open Price Analysis Multiple

variable {X Y F : Type} {A : Layout X Y} {face : Y → F} {n h f k B W M : Nat}
  {w : Y → Int} {x y : X} {c : Int} {H : Graph X} {δ : X → X → Int}

def opened (A : Layout X Y) (J : Index Y h) (w : Y → Int) (M : Nat) :=
  (J.list.filter (fun d => !(decide (w d = (M : Int))))).map fun d => (A.End d,A.vertex d)

def check (A : Layout X Y) (I : Index X n) (J : Index Y h) (w : Y → Int) (M : Nat) :
    Meter Nat :=
  let q := Strong.label I (opened A J w M)
  ⟨q.out.1,q.work+5*h+4⟩

def checkFee (n h : Nat) := Strong.fee n (depth n) h+5*h+4

theorem check_cost (A : Layout X Y) (I : Index X n) (J : Index Y h) (w : Y → Int) (M : Nat) :
    (check A I J w M).work ≤ checkFee n h := by
  let es := opened A J w M
  have short : es.length ≤ h := by
    unfold es opened
    rw [List.length_map]
    exact Nat.le_trans (List.length_filter_le ..) (Nat.le_of_eq J.length)
  have w := (Strong.label_spec I es (Nat.le_of_lt (depth_lt n))).2
  refine Nat.add_le_add_right (Nat.add_le_add_right (Nat.le_trans w ?_) _) _
  unfold Strong.fee Strong.adjCost Scatter.fee Strong.twoFee
  extend_count

theorem opened_iff (A : Layout X Y) (J : Index Y h) (w : Y → Int) (M : Nat) (x y : X) :
    (x,y) ∈ opened A J w M ↔ ∃ c, actual A w M x y c := by
  simp only [opened,List.mem_map,List.mem_filter,J.all,true_and,Bool.not_eq_true',
    decide_eq_false_iff_not,Prod.mk.injEq,actual]
  exact ⟨fun ⟨d,s,e,u⟩ => ⟨_,d,s,e,u,rfl⟩,fun ⟨_,d,s,e,u,_⟩ => ⟨d,s,e,u⟩⟩

theorem counted {es : List (X × X)} {j : Nat} {no : X → Nat}
    (arcs : ∀ x y, (x,y) ∈ es ↔ ∃ c, H x y c) (start : X)
    (q : Strong.Numbering es j no) :
    (j = 1 → Reaches H) ∧ (j ≠ 1 → IsDiameter H none) := by
  constructor
  · intro e x y
    have eq : no x = no y := by have := q.bounded x;have := q.bounded y;omega
    refine q.together x y eq (fun z => ∃ c, Walk H x z c) ⟨0,.nil _⟩ ?_
    rintro i y m ⟨_,p⟩
    obtain ⟨_,b⟩ := (arcs i y).mp m
    exact ⟨_,p.append (.one b)⟩
  intro ne
  have := q.bounded start
  obtain ⟨x,h⟩ := q.dense 1 (by omega)
  obtain ⟨y,b⟩ := q.dense 0 (by omega)
  have mono {x y a} (w : Walk H x y a) : no x ≤ no y := by
    induction w with
    | nil => exact Nat.le_refl _
    | step e _ ih => exact Nat.le_trans (q.mono _ _ ((arcs ..).mpr ⟨_,e⟩)) ih
  exact ⟨x,y,fun _ w => by have := mono w;omega⟩

theorem check_spec (A : Layout X Y) (I : Index X n) (J : Index Y h)
    (w : Y → Int) (M : Nat) (x : X) :
    let z := check A I J w M
    (z.out = 1 → Reaches (actual A w M)) ∧ (z.out ≠ 1 → IsDiameter (actual A w M) none) :=
  counted (opened_iff A J w M) x
    (Strong.label_spec I _ (Nat.le_of_lt (depth_lt n))).1

end Diameter.Signed
