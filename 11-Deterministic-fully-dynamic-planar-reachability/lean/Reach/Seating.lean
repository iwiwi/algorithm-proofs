module
public import Reach.Landmarks

@[expose] public section

/-! A concrete two-list frame, including the inverse rank and side. -/
namespace Reach.Tape
open Flux Words Contours
variable {X : Type}

theorem ordinal {l : List Nat} {x j : Nat} (nd : l.Nodup) (e : l[j]? = some x) :
    l.idxOf x = j := by
  induction l generalizing j with
  | nil => simp at e
  | cons a l ih =>
    cases j with
    | zero =>
      have : a = x := by simpa using e
      simp [this]
    | succ n =>
      obtain ⟨m,t⟩ := List.nodup_cons.mp nd
      rw [List.getElem?_cons_succ] at e
      have ne : a ≠ x :=
        fun eq => m (eq.symm ▸ List.mem_iff_getElem?.mpr ⟨_,e⟩)
      simp [List.idxOf_cons,beq_eq_false_iff_ne.mpr ne,ih t e]

def sideOf (v : Bool → List Nat) (x : Nat) := decide (x ∉ v false)

def frame (v : Bool → List Nat) : Frame Nat where
  len j := (v j).length
  port j i := (v j).getD i 0
  rank x := (v (sideOf v x)).idxOf x
  side := sideOf v

theorem list_stops (v : Bool → List Nat) (j : Bool) :
    stops ((frame v).port j) ((frame v).len j) = v j := by
  unfold stops frame
  apply List.ext_getElem (by simp)
  intro i m t
  simp [List.getD_eq_getElem?_getD,t]

structure Seating (u : X → Nat) (Z : Bool → List X) : Prop where
  inj : Inject u
  complete : ∀ x, ∃ j, x ∈ Z j
  once : ∀ j, (Z j).Nodup
  separate : ∀ x, x ∈ Z false → x ∉ Z true

def places (u : X → Nat) (Z : Bool → List X) (j : Bool) := (Z j).map u
def seats (u : X → Nat) (Z : Bool → List X) := frame (places u Z)

variable {u : X → Nat} {Z : Bool → List X}

theorem Seating.side (s : Seating u Z) {x : Nat} {j : Bool} (m : x ∈ places u Z j) :
    sideOf (places u Z) x = j := by
  cases j with
  | false => simp [sideOf,m]
  | true =>
    obtain ⟨w,h,rfl⟩ := List.mem_map.mp m
    have miss : u w ∉ places u Z false :=
      fun t => s.separate w ((pull s.inj _).mp t) h
    simp [sideOf,miss]

theorem Seating.indexed (s : Seating u Z) (j : Bool) :
    (places u Z j).Nodup := map_nd (s.once j) (fun _ _ _ _ e => s.inj e)

theorem Seating.matches (s : Seating u Z) :
    Fitted (seats u Z) (imageOf u) := by
  let v := places u Z
  constructor
  · intro j n e
    change n < (v j).length at e
    have m : (v j)[n] ∈ v j := List.getElem_mem e
    have side := s.side m
    have pos := ordinal (s.indexed j) (List.getElem?_eq_getElem e)
    obtain ⟨w,_,h⟩ := List.mem_map.mp m
    change u w = (v j)[n] at h
    have a : imageOf u (v j)[n] := ⟨w,h⟩
    change imageOf u ((v j).getD n 0) ∧ sideOf v ((v j).getD n 0) = j ∧
      (v (sideOf v ((v j).getD n 0))).idxOf ((v j).getD n 0) = n
    change sideOf v (v j)[n] = j at side
    simp [List.getD_eq_getElem?_getD,e,side,a]
    exact pos
  · rintro _ ⟨w,rfl⟩
    obtain ⟨j,m⟩ := s.complete w
    have hit : u w ∈ v j := List.mem_map_of_mem m
    have side : sideOf v (u w) = j := s.side hit
    obtain ⟨t,e⟩ := List.mem_iff_getElem?.mp hit
    have idx : (v j).idxOf (u w) = t := ordinal (s.indexed j) e
    obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp e
    change (v (sideOf v (u w))).idxOf (u w) < (v (sideOf v (u w))).length ∧
      (v (sideOf v (u w))).getD ((v (sideOf v (u w))).idxOf (u w)) 0 = u w
    rw [side,idx,List.getD_eq_getElem?_getD,e]
    exact ⟨lt,rfl⟩

theorem seat_count (u : X → Nat) (Z : Bool → List X) (j : Bool) :
    (seats u Z).len j = (Z j).length := by simp [seats,frame,places]

theorem count_all [DecidableEq X] {A : List X} (s : Seating u Z)
    (all : ∀ x, x ∈ A) (nd : A.Nodup) :
    total (seats u Z) = A.length := by
  have t : (Z false ++ Z true).Nodup :=
    List.nodup_append.mpr ⟨s.once _,s.once _,by
      rintro x a _ b rfl
      exact s.separate _ a b⟩
  have p : (Z false ++ Z true).Perm A := by
    apply List.perm_iff_count.mpr
    intro x
    obtain ⟨j,h⟩ := s.complete x
    have m : x ∈ Z false ++ Z true :=
      List.mem_append.mpr (by cases j; exact .inl h; exact .inr h)
    rw [t.count,nd.count,ite_eq_left m,ite_eq_left (all x)]
  rw [total,seat_count,seat_count,← List.length_append,p.length_eq]

end Reach.Tape
