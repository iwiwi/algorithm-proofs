module
public import Reach.PhaseSemantics

@[expose] public section

/-! Enumerate all page names and the small read set along the three routed paths. -/
namespace Reach.Snapshot
open Packed Wagner _root_.Reach.Sep Paths Rotation Model Cost
variable {n : Nat} {G D : Graph n} {x y : Fin n}
variable {H F : List (Op n)} {o : Op n} {L U K W : List (Key n)}

def complete : Nat → List Address
  | 0 => [[]]
  | d+1 => [] :: ((complete d).map (false :: ·) ++ (complete d).map (true :: ·))

theorem complete_mem {i : Address} {d : Nat} : i ∈ complete d ↔ i.length ≤ d := by
  induction d generalizing i with
  | zero => simp [complete]
  | succ d ih =>
    cases i with
    | nil => simp [complete]
    | cons b i => cases b <;> simp [complete,ih]

theorem complete_size (d : Nat) : (complete d).length+1 = 2*2^d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [complete,List.length_cons,List.length_append,List.length_map,Nat.pow_succ]
    omega

def initial : Address → List Address
  | [] => [[]]
  | b::i => [] :: (initial i).map (b :: ·)

theorem initial_size (i : Address) : (initial i).length = i.length+1 := by
  induction i with
  | nil => rfl
  | cons _ _ ih => simp [initial,ih]

theorem initial_mem {i j : Address} : i ∈ initial j ↔ i <+: j := by
  induction j generalizing i with
  | nil => simp [initial]
  | cons b j ih =>
    cases i with
    | nil => simp [initial]
    | cons a i => simp [initial,ih]; grind

def spine (L : List (Key n)) (o : Op n) : List Address :=
  (route o).flatMap fun e => initial (locate L e)

def family (i : Address) := [i,i++[false],i++[true]]

def repair (L : List (Key n)) (o : Op n) : List Address :=
  ((spine L o).flatMap family).filter fun i => decide (i.length ≤ tall n)

theorem spine_mem {i : Address} : i ∈ spine L o ↔ affected L o i := by
  unfold spine affected
  simp only [List.mem_flatMap,initial_mem]

theorem repair_mem {i : Address} :
    i ∈ repair L o ↔ wanted L o i ∧ i.length ≤ tall n := by
  simp only [repair,List.mem_filter,decide_eq_true_eq,List.mem_flatMap,spine_mem]
  refine and_congr ?_ Iff.rfl
  constructor
  · rintro ⟨j,t,p⟩
    simp only [family,List.mem_cons,List.not_mem_nil,or_false] at p
    rcases p with rfl|rfl|rfl
    · exact .inl t
    · exact .inr ⟨j,false,t,rfl⟩
    exact .inr ⟨j,true,t,rfl⟩
  rintro (h|⟨j,b,h,rfl⟩)
  · exact ⟨i,h,.head _⟩
  exact ⟨j,h,by cases b <;> simp [family]⟩

theorem repair_eq_of_routes (h : sameRoutes L K o) : repair L o = repair K o := by
  have e : spine L o = spine K o := by
    have k : (route o).map (fun e => initial (locate L e)) =
        (route o).map (fun e => initial (locate K e)) :=
      List.map_congr_left (fun e t => congrArg initial (h e t))
    simpa only [spine,List.flatMap_def] using congrArg List.flatten k
  rw [repair,repair,e]

theorem flatten {X Y : Type} {l : List X} {g : X → List Y} {k : Nat}
    (h : ∀ x ∈ l, (g x).length ≤ k) : (l.flatMap g).length ≤ l.length*k := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm _ k]
    exact Nat.add_le_add (h _ (.head _)) (ih (fun _ m => h _ (.tail _ m)))

theorem repair_size (L : List (Key n)) (o : Op n) :
    (repair L o).length ≤ 9*(tall n+1) := by
  have k : (spine L o).length ≤ 3*(tall n+1) := by
    apply flatten (l:=route o)
    intro e _
    rw [initial_size]; exact Nat.add_le_add_right (locate_size ..) _
  have a := flatten (g:=family) (l:=spine L o) (k:=3) (fun _ _ => Nat.le_refl _)
  exact Nat.le_trans (List.length_filter_le ..) (by omega)

end Reach.Snapshot
